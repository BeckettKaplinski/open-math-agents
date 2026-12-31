import OMAStatements.S_arxiv_2603_27559_c2

/-!
# 通过置换的轨道商图提升奇环

证明的轨道模型、奇环提取和 TF 论证改编自 Jaime Nistal 与 OpenAI Codex 的 Lean 形式化（Apache-2.0，见仓库 LICENSE）
https://github.com/n1stal/conjecture-lab/tree/370e32fb5b877fb440871c29d6cd188608770932/PalomarPackages/MizziCousins

本文件合并 MizziCycle、MizziModel、MizziOddGraph、MizziLift、MizziQuotient、
MizziPerm 和 MizziTF 的相关证明，使用题面中的环定义，改用图同构接口。
末段通过逐点记录换层情况，将双覆盖论证推广到所有连通简单图。

设 p 是两种顶点标号给出的置换。在每条轨道上取整数坐标，则邻接关系只依赖
两个坐标的和。若有关轨道的商图可以二染色，沿两种颜色反向平移将给出
被假设排除的同构或自同构。因此商图有奇环。下文用交替平移在原图中
构造两个顶点不交的等长环，或把商图的奇环绕两圈得到一个简单倍长环。
-/

namespace OMA.S_arxiv_2603_27559_c2

/-! ### 沿奇环依次解相邻顶点的坐标和方程。闭合时的奇偶性决定选用哪张图。 -/

def alt (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

theorem alt_zero : alt 0 = 1 := rfl
theorem alt_succ (i : ℕ) : alt (i+1) = -alt i := by
  unfold alt
  split_ifs <;> omega

def lbl (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => r i - lbl r i

theorem lbl_succ (r : ℕ → ℤ) (i : ℕ) : lbl r (i+1) = r i - lbl r i := rfl

def corr (b : ℤ) (i : ℕ) := if i % 2 = 0 then 0 else -b

theorem corr_succ (b : ℤ) (i : ℕ) : corr b i + corr b (i+1) = -b := by
  unfold corr
  split_ifs <;> omega

theorem labels (k : ℕ) (hk : k % 2 = 1) (r : ℕ → ℤ) :
    ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ ∃ x : ℕ → ℤ,
      ∀ i : Fin k, x i.val + x (cycleNext (by omega : 0 < k) i).val = r i.val - b := by
  let c := lbl r k
  let b := c % 2
  let s := c / 2
  let x := fun i => lbl r i + alt i * s + corr b i
  have hb : b = 0 ∨ b = 1 := by dsimp [b]; omega
  have hxk : x k = x 0 := by
    dsimp [x, alt, corr]
    simp [hk, lbl]
    dsimp [c, b, s]
    omega
  refine ⟨b,hb,x,?_⟩
  intro i
  have hs : x i.val + x (i.val+1) = r i.val - b := by
    dsimp [x]
    rw [lbl_succ, alt_succ, neg_mul]
    have := corr_succ b i.val
    omega
  by_cases h : i.val+1=k
  · simpa [cycleNext,h,hxk] using hs
  · have : i.val+1<k := by omega
    simpa [cycleNext, Nat.mod_eq_of_lt this] using hs

theorem labels_no_shift (k : ℕ) (hk : k % 2 = 1) (r : ℕ → ℤ)
    (hc : lbl r k % 2 = 0) :
    ∃ x : ℕ → ℤ, ∀ i : Fin k,
      x i.val + x (cycleNext (by omega : 0 < k) i).val = r i.val := by
  let s := lbl r k / 2
  let x := fun i => lbl r i + alt i * s
  have hxk : x k = x 0 := by
    dsimp [x, alt]
    simp [hk, lbl]
    dsimp [s]
    omega
  refine ⟨x,?_⟩
  intro i
  have hs : x i.val + x (i.val+1) = r i.val := by
    dsimp [x]
    rw [lbl_succ, alt_succ, neg_mul]
    omega
  by_cases h : i.val+1=k
  · simpa [cycleNext,h,hxk] using hs
  · have : i.val+1<k := by omega
    simpa [cycleNext, Nat.mod_eq_of_lt this] using hs

theorem lbl_last_add (r : ℕ → ℤ) (k : ℕ) (hk : 0<k) (t : ℤ) :
    lbl (fun i => if i = k-1 then r i + t else r i) k = lbl r k + t := by
  have he (j : ℕ) (hj : j<k) : lbl (fun i => if i = k-1 then r i+t else r i) j = lbl r j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [lbl_succ,lbl_succ,ih (by omega)]
      have : j ≠ k-1 := by omega
      simp [this]
  have hk' : k=(k-1)+1 := by omega
  have hl := lbl_succ (fun i => if i = k-1 then r i+t else r i) (k-1)
  have hr := lbl_succ r (k-1)
  rw [←hk'] at hl hr
  rw [hl,hr,he _ (by omega)]
  simp
  ring

/-! ### 轨道坐标与环的提升。轨道编号保证不同位置不会重合，周期保证两次经过同一轨道时顶点不同。 -/

structure OrbitModel (V I : Type) where
  m : I → ℕ
  m_pos : ∀ i, 0 < m i
  point : I → ℤ → V
  eq_iff : ∀ i j x y, point i x = point j y ↔ i=j ∧ (m i:ℤ) ∣ (x-y)
  cover : ∀ v, ∃ i x, point i x = v

namespace OrbitModel
variable {V I : Type} (M : OrbitModel V I)
variable (R : I → I → ℤ → Prop)

def Fits (A : V → V → Prop) (b : ℤ) : Prop :=
  ∀ i j x y, A (M.point i x) (M.point j y) ↔ R i j (x+y+b)

theorem not_dvd_small (i : I) {t : ℤ} (ht : 0<t) (hmt : t < (M.m i:ℤ)) :
    ¬ (M.m i:ℤ) ∣ t := by
  intro h
  exact (not_le_of_gt hmt) (Int.le_of_dvd ht h)

theorem lift_injective {k : ℕ} (f : Fin k → I) (hf : Function.Injective f) (x : ℕ → ℤ) :
    Function.Injective (fun i : Fin k => M.point (f i) (x i.val)) := by
  intro i j e
  exact hf ((M.eq_iff ..).mp e).1

theorem lift_cycle {A : V → V → Prop} {b : ℤ}
    (hfit : M.Fits R A b) {k : ℕ} (hk : 0<k) (f : Fin k → I)
    (hf : Function.Injective f) (x : ℕ → ℤ)
    (h : ∀ i, R (f i) (f (cycleNext hk i)) (x i.val + x (cycleNext hk i).val + b)) :
    CycleAt A hk (fun i => M.point (f i) (x i.val)) := by
  refine ⟨M.lift_injective f hf x, ?_⟩
  intro i
  exact (hfit ..).2 (h i)

theorem lift_two {A : V → V → Prop} {b : ℤ}
    (hfit : M.Fits R A b) {k : ℕ} (hk : k%2=1) (f : Fin k → I)
    (hf : Function.Injective f) (x : ℕ → ℤ)
    (h : ∀ i, R (f i) (f (cycleNext (by omega : 0<k) i))
      (x i.val + x (cycleNext (by omega : 0<k) i).val + b))
    (t : ℤ) (ht : 0<t) (htm : ∀ i, t < (M.m (f i):ℤ))
    (hclose : ∀ i j z, (M.m j:ℤ) ∣ (2*t) → R i j z → R i j (z+2*t))
    (hperiod : (M.m (f ⟨0,by omega⟩):ℤ) ∣ (2*t)) :
    HasTwo A k := by
  have hk0 : 0<k := by omega
  let y := fun i => x i + alt i * t
  have hy (i : Fin k) :
      R (f i) (f (cycleNext hk0 i)) (y i.val + y (cycleNext hk0 i).val + b) := by
    by_cases hi : i.val+1 = k
    · have hz : cycleNext hk0 i = ⟨0,hk0⟩ := by
        apply Fin.ext
        simp [cycleNext,hi]
      have ha : alt i.val = 1 := by
        unfold alt
        have : i.val % 2 = 0 := by omega
        simp [this]
      have hh := h i
      rw [hz] at hh ⊢
      have hh' := hclose _ _ _ hperiod hh
      dsimp [y]
      rw [ha,alt_zero]
      convert hh' using 1
      ring
    · have hil : i.val+1<k := by omega
      have hz : (cycleNext hk0 i).val = i.val+1 := Nat.mod_eq_of_lt hil
      have hh := h i
      dsimp [y]
      rw [hz,alt_succ,neg_mul]
      rw [hz] at hh
      convert hh using 1
      ring
  refine ⟨hk0,_,_,M.lift_cycle R hfit hk0 f hf x h,
    M.lift_cycle R hfit hk0 f hf y hy,?_⟩
  intro i j e
  have h' := (M.eq_iff ..).mp e
  have hij := hf h'.1
  subst j
  dsimp [y] at h'
  have hd := h'.2
  have hd' : (M.m (f i):ℤ) ∣ t := by
    unfold alt at hd
    split_ifs at hd with hh
    · have hq : x i.val - (x i.val + 1*t) = -t := by ring
      rw [hq, Int.dvd_neg] at hd
      exact hd
    · have hq : x i.val - (x i.val + -1*t) = t := by ring
      rwa [hq] at hd
  exact M.not_dvd_small (f i) ht (htm i) hd'

def modIndex {k : ℕ} (hk : 0<k) (i : Fin (2*k)) : Fin k :=
  ⟨i.val % k, Nat.mod_lt _ hk⟩

theorem next_modIndex {k : ℕ} (hk : 0<k) (i : Fin (2*k)) :
    modIndex hk (cycleNext (by omega : 0<2*k) i) = cycleNext hk (modIndex hk i) := by
  apply Fin.ext
  simp only [modIndex,cycleNext]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left k 2)]
  exact (Nat.mod_add_mod _ _ _).symm

theorem modIndex_two {k : ℕ} (hk : 0<k) (i j : Fin (2*k))
    (h : modIndex hk i = modIndex hk j) :
    i.val=j.val ∨ i.val=j.val+k ∨ j.val=i.val+k := by
  have him := Nat.mod_add_div i.val k
  have hjm := Nat.mod_add_div j.val k
  have hmod : i.val%k=j.val%k := congrArg Fin.val h
  have hi : i.val / k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hj : j.val / k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hi' : i.val/k=0 ∨ i.val/k=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hi)
  have hj' : j.val/k=0 ∨ j.val/k=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hj)
  rcases hi' with hi'|hi' <;> rcases hj' with hj'|hj' <;> simp [hi',hj'] at him hjm <;> omega

theorem next_parity {k : ℕ} (hk : 0<k) (i : Fin (2*k)) :
    (cycleNext (by omega : 0<2*k) i).val % 2 = 1 - i.val%2 := by
  by_cases h : i.val+1=2*k
  · simp [cycleNext,h]
    omega
  · have hl : i.val+1<2*k := by omega
    simp [cycleNext,Nat.mod_eq_of_lt hl]
    omega

theorem lift_double {A : V → V → Prop} {b c : ℤ}
    (hfit : M.Fits R A c) {k : ℕ} (hk : k%2=1) (f : Fin k → I)
    (hf : Function.Injective f) (x : ℕ → ℤ)
    (h : ∀ i, R (f i) (f (cycleNext (by omega : 0<k) i))
      (x i.val + x (cycleNext (by omega : 0<k) i).val + b))
    (p q : ℤ) (hpq : p+q+c=b)
    (hdist : ∀ i, ¬ (M.m (f i):ℤ) ∣ (p-q)) :
    HasCycle A (2*k) := by
  have hk0 : 0<k := by omega
  let v := fun i : Fin (2*k) =>
    M.point (f (modIndex hk0 i)) (x (modIndex hk0 i).val + if i.val%2=0 then p else q)
  refine ⟨by omega,v,?_,?_⟩
  · intro i j e
    have h' := (M.eq_iff ..).mp e
    have he := hf h'.1
    rcases modIndex_two hk0 i j he with h0|h1|h2
    · exact Fin.ext h0
    · have hp : i.val%2 ≠ j.val%2 := by omega
      have hd := h'.2
      rw [he] at hd
      by_cases hi : i.val%2=0
      · have hj : j.val%2≠0 := by omega
        simp [hi,hj] at hd
        exact (hdist (modIndex hk0 j) hd).elim
      · have hj : j.val%2=0 := by omega
        simp [hi,hj] at hd
        have heq : q-p = -(p-q) := by ring
        rw [heq,Int.dvd_neg] at hd
        exact (hdist (modIndex hk0 j) hd).elim
    · have hp : i.val%2 ≠ j.val%2 := by omega
      have hd := h'.2
      rw [he] at hd
      by_cases hi : i.val%2=0
      · have hj : j.val%2≠0 := by omega
        simp [hi,hj] at hd
        exact (hdist (modIndex hk0 j) hd).elim
      · have hj : j.val%2=0 := by omega
        simp [hi,hj] at hd
        have heq : q-p = -(p-q) := by ring
        rw [heq,Int.dvd_neg] at hd
        exact (hdist (modIndex hk0 j) hd).elim
  · intro i
    dsimp [v]
    apply (hfit ..).2
    rw [next_modIndex]
    have hh := h (modIndex hk0 i)
    have hp := next_parity hk0 i
    by_cases hi : i.val%2=0
    · simp [hi] at hp
      have hn : (cycleNext (by omega : 0<2*k) i).val%2≠0 := by omega
      simp [hi,hn]
      convert hh using 1
      omega
    · have hi' : i.val%2=1 := by omega
      have hn : (cycleNext (by omega : 0<2*k) i).val%2=0 := by omega
      simp [hi,hn]
      convert hh using 1
      omega
end OrbitModel

/-! ### 取最短奇闭游走。若有重复顶点，切开后有一段是更短的奇闭游走。 -/

open SimpleGraph

theorem odd_walk_or_coloring {I : Type} (G : SimpleGraph I) :
    (∃ (v : I) (p : G.Walk v v), p.length%2=1) ∨
      (∃ color : I→Bool, ∀ i j, G.Adj i j → color i≠color j) := by
  classical
  by_cases h : ∃ (v : I) (p : G.Walk v v), p.length%2=1
  · exact Or.inl h
  · right
    let S : Setoid I := ⟨G.Reachable,⟨fun _=>Reachable.rfl,fun h=>h.symm,fun h h' => h.trans h'⟩⟩
    let rep (i : I) : I := (Quotient.mk S i).out
    have hr (i : I) : G.Reachable (rep i) i := Quotient.exact (Quotient.out_eq (Quotient.mk S i))
    let p (i : I) : G.Walk (rep i) i := Classical.choice (hr i)
    let color := fun i => decide ((p i).length%2=0)
    refine ⟨color,?_⟩
    intro i j hij he
    have hre : rep i = rep j := congrArg Quotient.out (Quotient.sound (s := S) hij.reachable)
    let wi := p i
    let wj := (p j).copy hre.symm rfl
    let w : G.Walk (rep i) (rep i) := wi.append ((Walk.cons hij wj.reverse))
    apply h
    refine ⟨_,w,?_⟩
    have hp : (p i).length%2 = (p j).length%2 := by
      dsimp [color] at he
      by_cases hi : (p i).length%2=0 <;> by_cases hj : (p j).length%2=0 <;>
        simp [hi,hj] at he <;> omega
    dsimp [w,wi,wj]
    simp only [Walk.length_append,Walk.length_cons,Walk.length_reverse,Walk.length_copy]
    omega

theorem odd_walk_has_cycle {I : Type} (G : SimpleGraph I)
    (h : ∃ (v : I) (p : G.Walk v v), p.length%2=1) :
    ∃ k : ℕ, 3≤k ∧ k%2=1 ∧ HasCycle G.Adj k := by
  classical
  let P := fun k => k%2=1 ∧ ∃ (v : I) (p : G.Walk v v), p.length=k
  have hP : ∃ k, P k := by
    obtain ⟨v,p,hp⟩ := h
    exact ⟨p.length,hp,v,p,rfl⟩
  let k := Nat.find hP
  obtain ⟨hk,v,p,hp⟩ := Nat.find_spec hP
  have hk0 : 0<k := by omega
  have hd (i : Fin k) : p.getVert i.val ≠ p.getVert (i.val+1) := by
    exact (p.adj_getVert_succ (by omega)).ne
  have h3 : 3≤k := by
    by_contra hn
    have he : k=1 := by omega
    have hi := hd ⟨0,hk0⟩
    have h1 : p.length=1 := hp.trans he
    have h2 := p.getVert_length
    rw [h1] at h2
    exact hi (by simpa using h2.symm)
  let f := fun i : Fin k => p.getVert i.val
  refine ⟨k,h3,hk,hk0,f,?_,?_⟩
  · intro i j he
    by_contra hij
    have hne : i.val≠j.val := fun h => hij (Fin.ext h)
    wlog hlt : i.val<j.val generalizing i j
    · exact this (i:=j) (j:=i) he.symm (Ne.symm hij) (Ne.symm hne) (by omega)
    have hrr : p.getVert i.val=p.getVert j.val := he
    let a := (p.drop i.val).take (j.val-i.val)
    have ha : (p.drop i.val).getVert (j.val-i.val)=p.getVert j.val := by
      rw [Walk.drop_getVert]
      congr 1
      omega
    let a' := a.copy rfl (ha.trans hrr.symm)
    let b := (p.drop j.val).append ((p.take i.val).copy rfl hrr)
    have hla : a'.length=j.val-i.val := by
      dsimp [a',a]
      rw [Walk.length_copy,Walk.take_length,Walk.drop_length]
      omega
    have hlb : b.length=k-(j.val-i.val) := by
      dsimp [b]
      rw [Walk.length_append,Walk.drop_length,Walk.length_copy,Walk.take_length]
      omega
    have hmin (l : ℕ) (hl : l<k) : ¬P l := fun h => (Nat.find_min' hP h).not_gt hl
    by_cases haodd : a'.length%2=1
    · exact hmin a'.length (by omega) ⟨haodd,_,a',rfl⟩
    · have hbodd : b.length%2=1 := by omega
      exact hmin b.length (by omega) ⟨hbodd,_,b,rfl⟩
  · intro i
    dsimp [f]
    have h := p.adj_getVert_succ (i:=i.val) (by omega)
    by_cases he : i.val+1=k
    · have h2 := p.getVert_length
      rw [hp] at h2
      rw [he,h2] at h
      simpa [cycleNext,he] using h
    · have hl : i.val+1<k := by omega
      simpa [cycleNext,Nat.mod_eq_of_lt hl] using h

theorem coloring_or_odd_cycle {I : Type} (G : SimpleGraph I) :
    (∃ color : I→Bool, ∀ i j, G.Adj i j → color i≠color j) ∨
      (∃ k : ℕ, 3≤k ∧ k%2=1 ∧ HasCycle G.Adj k) := by
  rcases odd_walk_or_coloring G with h|h
  · exact Or.inr (odd_walk_has_cycle G h)
  · exact Or.inl h

/-! ### 偶长度轨道上取最短周期的一半作交替位移。奇长度轨道上可用一个奇周期调整闭合条件。 -/

namespace OrbitModel
variable {V I : Type} (M : OrbitModel V I) (R : I → I → ℤ → Prop)

def Periodic : Prop := ∀ i j z t, ((M.m i:ℤ) ∣ t ∨ (M.m j:ℤ) ∣ t) →
  (R i j z ↔ R i j (z+t))

theorem periodic_of_fits {A : V → V → Prop} (h : M.Fits R A 0) : M.Periodic R := by
  intro i j z t hd
  rcases hd with hd|hd
  · have he : M.point i 0 = M.point i t := (M.eq_iff ..).2 ⟨rfl, by simpa using Int.dvd_neg.mpr hd⟩
    have h1 := h i j 0 z
    have h2 := h i j t z
    rw [he] at h1
    simpa [add_comm] using h1.symm.trans h2
  · have he : M.point j z = M.point j (z+t) := (M.eq_iff ..).2 ⟨rfl, by
      have : z-(z+t) = -t := by ring
      rw [this,Int.dvd_neg]; exact hd⟩
    have h1 := h i j 0 z
    have h2 := h i j 0 (z+t)
    rw [he] at h1
    simpa using h1.symm.trans h2

theorem next_eq_add {k : ℕ} (hk:0<k) (i:Fin k) :
    cycleNext hk i = i + ⟨1%k,Nat.mod_lt _ hk⟩ := by
  apply Fin.ext
  simp only [cycleNext,Fin.add_def]
  rw [Nat.add_mod i.val 1 k,Nat.mod_eq_of_lt i.isLt]

theorem rotate_min {k : ℕ} (hk : 0<k) (f : Fin k → I) (hf : Function.Injective f)
    (E : I→I→Prop) (hE : ∀ i, E (f i) (f (cycleNext hk i))) :
    ∃ g : Fin k→I, Function.Injective g ∧ (∀ i, E (g i) (g (cycleNext hk i))) ∧
      (∀ i, M.m (g ⟨0,hk⟩) ≤ M.m (g i)) ∧ (∀ i, ∃ j, g i = f j) := by
  classical
  let F := Finset.univ.image (M.m ∘ f)
  have hF : F.Nonempty := ⟨M.m (f ⟨0,hk⟩),Finset.mem_image.mpr ⟨⟨0,hk⟩,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.min'_mem F hF)
  let _ : NeZero k := ⟨by omega⟩
  let g := fun i => f (i+j)
  have hzero : (⟨0,hk⟩ : Fin k) = 0 := by
    apply Fin.ext
    simp
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i l h
    exact add_right_cancel (hf h)
  · intro i
    have hh := hE (i+j)
    dsimp [g]
    rw [next_eq_add] at hh ⊢
    simpa [add_assoc,add_left_comm,add_comm] using hh
  · intro i
    change M.m (f (⟨0,hk⟩+j)) ≤ M.m (f (i+j))
    rw [hzero,zero_add]
    change M.m (f j) = F.min' hF at hj
    rw [hj]
    exact Finset.min'_le F _ (Finset.mem_image.mpr ⟨i+j,Finset.mem_univ _,rfl⟩)
  · intro i
    exact ⟨i+j,rfl⟩

theorem edge_sums {k : ℕ} (hk : 0<k) (f : Fin k→I)
    (h : ∀ i, ∃ z, R (f i) (f (cycleNext hk i)) z) :
    ∃ r : ℕ→ℤ, ∀ i : Fin k, R (f i) (f (cycleNext hk i)) (r i.val) := by
  classical
  let r := fun n => if hn : n<k then Classical.choose (h ⟨n,hn⟩) else 0
  refine ⟨r,?_⟩
  intro i
  have hh := Classical.choose_spec (h i)
  simpa [r,i.isLt] using hh

theorem even_cycle_pair {A B : V→V→Prop} (hA : M.Fits R A 0)
    (hB : M.Fits R B 1) {k : ℕ} (hk : k%2=1)
    (f : Fin k→I) (hf : Function.Injective f)
    (he : ∀ i, M.m (f i)%2=0)
    (h : ∀ i, ∃ z, R (f i) (f (cycleNext (by omega : 0<k) i)) z) :
    (HasTwo A k ∧ HasCycle B (2*k)) ∨ (HasTwo B k ∧ HasCycle A (2*k)) := by
  have hk0 : 0<k := by omega
  obtain ⟨g,hg,hge,hmin,hgf⟩ := M.rotate_min hk0 f hf (fun i j => ∃ z, R i j z) h
  have he' (i : Fin k) : M.m (g i)%2=0 := by
    obtain ⟨j,hj⟩ := hgf i
    simpa [hj] using he j
  obtain ⟨r,hr⟩ := edge_sums R hk0 g hge
  obtain ⟨b,hb,x,hx⟩ := labels k hk r
  have hh (i : Fin k) : R (g i) (g (cycleNext hk0 i)) (x i.val+x (cycleNext hk0 i).val+b) := by
    rw [hx]
    simpa using hr i
  let t : ℤ := (M.m (g ⟨0,hk0⟩):ℤ)/2
  have h2t : 2*t = (M.m (g ⟨0,hk0⟩):ℤ) := by
    dsimp [t]
    have := he' ⟨0,hk0⟩
    omega
  have ht : 0<t := by
    have := M.m_pos (g ⟨0,hk0⟩)
    omega
  have htm (i : Fin k) : t < (M.m (g i):ℤ) := by
    have := hmin i
    omega
  have hper := M.periodic_of_fits R hA
  have hcl (i j : I) (z : ℤ) (hd : (M.m j:ℤ)∣2*t) : R i j z → R i j (z+2*t) :=
    (hper i j z (2*t) (Or.inr hd)).1
  have hpd : (M.m (g ⟨0,hk0⟩):ℤ) ∣ 2*t := by rw [h2t]
  have hnd (i : Fin k) : ¬ (M.m (g i):ℤ)∣1 := by
    apply M.not_dvd_small _ (by decide)
    have := he' i
    have := M.m_pos (g i)
    omega
  rcases hb with hb|hb
  · subst b
    exact Or.inl ⟨M.lift_two R hA hk g hg x hh t ht htm hcl hpd,
      M.lift_double R hB hk g hg x hh 0 (-1) (by norm_num) (by simpa using hnd)⟩
  · subst b
    exact Or.inr ⟨M.lift_two R hB hk g hg x hh t ht htm hcl hpd,
      M.lift_double R hA hk g hg x hh 1 0 (by norm_num) (by simpa using hnd)⟩

theorem odd_cycle_both {A : V→V→Prop} (hA : M.Fits R A 0)
    {k : ℕ} (hk : k%2=1) (f : Fin k→I) (hf : Function.Injective f)
    (ho : ∀ i, M.m (f i)%2=1 ∧ 1<M.m (f i))
    (h : ∀ i, ∃ z, R (f i) (f (cycleNext (by omega : 0<k) i)) z) :
    HasCycle A k ∧ HasCycle A (2*k) := by
  have hk0 : 0<k := by omega
  obtain ⟨r,hr⟩ := edge_sums R hk0 f h
  let t : ℤ := M.m (f ⟨0,hk0⟩)
  have ht : t%2=1 := by
    dsimp [t]
    have := (ho ⟨0,hk0⟩).1
    omega
  let s := fun i => if i=k-1 then r i + t else r i
  have hper := M.periodic_of_fits R hA
  have hsr (i : Fin k) : R (f i) (f (cycleNext hk0 i)) (s i.val) := by
    dsimp [s]
    by_cases hi : i.val=k-1
    · have hz : cycleNext hk0 i = ⟨0,hk0⟩ := by
        apply Fin.ext
        have : i.val+1=k := by omega
        simp [cycleNext,this]
      rw [if_pos hi]
      exact (hper _ _ _ t (Or.inr (by rw [hz]))).1 (hr i)
    · simpa [hi] using hr i
  let q := if lbl r k %2=0 then r else s
  have hqpar : lbl q k %2=0 := by
    dsimp [q]
    split_ifs with hp
    · exact hp
    · rw [show lbl s k = lbl r k + t from lbl_last_add r k hk0 t]
      omega
  have hq (i : Fin k) : R (f i) (f (cycleNext hk0 i)) (q i.val) := by
    dsimp [q]
    split_ifs
    · exact hr i
    · exact hsr i
  obtain ⟨x,hx⟩ := labels_no_shift k hk q hqpar
  have hh (i : Fin k) : R (f i) (f (cycleNext hk0 i)) (x i.val+x (cycleNext hk0 i).val+0) := by
    rw [add_zero,hx]
    exact hq i
  refine ⟨⟨hk0,_,M.lift_cycle R hA hk0 f hf x hh⟩,
    M.lift_double R hA hk f hf x hh 1 (-1) (by norm_num) ?_⟩
  intro i
  apply M.not_dvd_small _ (by decide)
  have := (ho i).1
  have := (ho i).2
  omega
end OrbitModel

/-! ### 用轨道平移排除商图的二染色。图对使用偶长度轨道，非对称图使用所有非平凡轨道。 -/

open scoped BigOperators
namespace OrbitModel
variable {V I : Type} (M : OrbitModel V I) (R : I → I → ℤ → Prop)

noncomputable def idx (v : V) : I := Classical.choose (M.cover v)
noncomputable def idxLabel (v : V) : ℤ := Classical.choose (Classical.choose_spec (M.cover v))
theorem idxLabel_spec (v : V) : M.point (M.idx v) (M.idxLabel v) = v :=
  Classical.choose_spec (Classical.choose_spec (M.cover v))

noncomputable def move (s : I→ℤ) (v : V) : V := M.point (M.idx v) (M.idxLabel v+s (M.idx v))

theorem move_point (s : I→ℤ) (i : I) (x : ℤ) :
    M.move s (M.point i x) = M.point i (x+s i) := by
  let v := M.point i x
  have h := (M.eq_iff ..).1 (M.idxLabel_spec v)
  unfold move
  change M.point (M.idx v) (M.idxLabel v+s (M.idx v)) = _
  apply (M.eq_iff ..).2
  refine ⟨h.1,?_⟩
  have hi := h.1
  rw [hi] at h ⊢
  have he : M.idxLabel v+s i-(x+s i) = M.idxLabel v-x := by ring
  rw [he]
  exact h.2

noncomputable def moveEquiv (s : I→ℤ) : V≃V where
  toFun := M.move s
  invFun := M.move (fun i => -s i)
  left_inv v := by
    obtain ⟨i,x,rfl⟩ := M.cover v
    rw [M.move_point,M.move_point]
    congr 1
    ring
  right_inv v := by
    obtain ⟨i,x,rfl⟩ := M.cover v
    rw [M.move_point,M.move_point]
    congr 1
    ring

theorem symm_of_fits {A : V→V→Prop} (hA : M.Fits R A 0)
    (hs : ∀ u v, A u v ↔ A v u) : ∀ i j z, R i j z ↔ R j i z := by
  intro i j z
  have h1 := hA i j 0 z
  have h2 := hA j i z 0
  simpa using h1.symm.trans ((hs _ _).trans h2)

theorem no_self_two {A B : V→V→Prop} (hA : M.Fits R A 0) (hB : M.Fits R B 1)
    (ha : ∀ u, ¬ A u u) (hb : ∀ u, ¬ B u u) : ∀ i z, ¬R i i z := by
  intro i z h
  let x := z/2
  by_cases he : z%2=0
  · have hz : x+x+0=z := by dsimp [x]; omega
    exact ha _ ((hA i i x x).2 (hz ▸ h))
  · have hz : x+x+1=z := by dsimp [x]; omega
    exact hb _ ((hB i i x x).2 (hz ▸ h))

theorem no_self_odd {A : V→V→Prop} (hA : M.Fits R A 0)
    (ha : ∀ u, ¬ A u u) (ho : ∀ i, M.m i %2=1) : ∀ i z, ¬ R i i z := by
  intro i z hR
  let s := if z%2=0 then z else z+(M.m i:ℤ)
  have hs : s%2=0 := by
    dsimp [s]; split_ifs <;> have := ho i <;> omega
  have hr : R i i s := by
    dsimp [s]
    split_ifs
    · exact hR
    · exact (M.periodic_of_fits R hA i i z _ (Or.inl (Int.dvd_refl _))).1 hR
  let x := s/2
  have hz : x+x+0=s := by dsimp [x]; omega
  exact ha _ ((hA i i x x).2 (hz ▸ hr))

def quotientGraph (P : I→Prop) (hs : ∀ i j z, R i j z ↔ R j i z) : SimpleGraph I where
  Adj i j := P i ∧ P j ∧ i≠j ∧ ∃ z, R i j z
  symm := ⟨by
    intro i j h
    obtain ⟨hi,hj,hn,z,hz⟩ := h
    exact ⟨hj,hi,Ne.symm hn,z,(hs _ _ _).1 hz⟩⟩
  loopless := ⟨fun i h => h.2.2.1 rfl⟩

theorem odd_common_multiple [Fintype I] :
    ∃ q : ℤ, q%2=1 ∧ ∀ i, M.m i %2=1 → (M.m i:ℤ)∣q := by
  classical
  let f : I→ℤ := fun i => if M.m i%2=1 then M.m i else 1
  let q := ∏ i, f i
  have hp (i : I) : f i %2=1 := by
    dsimp [f]
    split_ifs with he
    · exact_mod_cast he
    · decide
  have hprod (s : Finset I) : (∏ i∈s, f i)%2=1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Int.mul_emod,hp,ih]
      decide
  refine ⟨q,hprod _,?_⟩
  intro i hi
  have hd := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  simpa [f,hi,q] using hd

theorem even_coloring_iso [Fintype I] {A B : V→V→Prop}
    (hA : M.Fits R A 0) (hB : M.Fits R B 1)
    (hself : ∀ i z, ¬R i i z)
    (color : I→Bool)
    (hcolor : ∀ i j, M.m i%2=0 → M.m j%2=0 → i≠j →
        (∃ z, R i j z) → color i≠color j) :
    ∃ e : V≃V, ∀ u v, B u v ↔ A (e u) (e v) := by
  classical
  obtain ⟨q,hq,hqd⟩ := M.odd_common_multiple
  let t : ℤ := (q+1)/2
  let s := fun i => if M.m i%2=0 ∧ color i then 1-t else t
  have hsum (i j : I) (hij : ∃ z, R i j z) :
      s i+s j=1 ∨ ((M.m i:ℤ)∣(s i+s j-1) ∨ (M.m j:ℤ)∣(s i+s j-1)) := by
    have hi : i≠j := by
      intro h; subst j; obtain ⟨z,hz⟩ := hij; exact hself _ _ hz
    by_cases hei : M.m i%2=0
    · by_cases hej : M.m j%2=0
      · left
        have hcl := hcolor i j hei hej hi hij
        cases hc : color i <;> cases hd : color j <;> simp [s,hei,hej,hc,hd] at hcl ⊢
      · right
        right
        have hd := hqd j (by omega)
        have he : t+t-1=q := by dsimp [t]; omega
        simp only [s,hej,false_and,ite_false]
        split_ifs
        · rw [show 1-t+t-1=0 by ring]; simp
        · rwa [he]
    · right
      left
      have hd := hqd i (by omega)
      have he : t+t-1=q := by dsimp [t]; omega
      simp only [s,hei,false_and,ite_false]
      split_ifs
      · rw [show t+(1-t)-1=0 by ring]; simp
      · rwa [he]
  refine ⟨M.moveEquiv s,?_⟩
  intro u v
  obtain ⟨i,x,rfl⟩ := M.cover u
  obtain ⟨j,y,rfl⟩ := M.cover v
  change B (M.point i x) (M.point j y) ↔ A (M.move s _) (M.move s _)
  rw [M.move_point,M.move_point,hB,hA,add_zero]
  by_cases h : ∃ z, R i j z
  · rcases hsum i j h with he|hd
    · have hh : x+s i+(y+s j)=x+y+1 := by omega
      rw [hh]
    · have hh : x+y+1+(s i+s j-1)=x+s i+(y+s j) := by ring
      rw [←hh]
      exact M.periodic_of_fits R hA _ _ _ _ hd
  · exact iff_of_false (fun hz=>h ⟨_,hz⟩) (fun hz=>h ⟨_,hz⟩)

theorem moved_coloring_auto {A : V→V→Prop} (hA : M.Fits R A 0)
    (hself : ∀ i z, ¬R i i z) (hmove : ∃ i, 1<M.m i)
    (color : I→Bool)
    (hc : ∀ i j, 1<M.m i → 1<M.m j → i≠j → (∃ z, R i j z) → color i≠color j) :
    ∃ e : V≃V, (∀ u v, A u v ↔ A (e u) (e v)) ∧ ∃ v, e v≠v := by
  classical
  let s : I→ℤ := fun i => if 1<M.m i then (if color i then 1 else -1) else 0
  refine ⟨M.moveEquiv s,?_,?_⟩
  · intro u v
    obtain ⟨i,x,rfl⟩ := M.cover u
    obtain ⟨j,y,rfl⟩ := M.cover v
    change A (M.point i x) (M.point j y) ↔ A (M.move s _) (M.move s _)
    rw [M.move_point,M.move_point,hA,hA,add_zero,add_zero]
    by_cases h : ∃ z, R i j z
    · have hi : i≠j := by
        intro he; subst j; obtain ⟨z,hz⟩ := h; exact hself _ _ hz
      by_cases hmi : 1<M.m i
      · by_cases hmj : 1<M.m j
        · have hcl := hc i j hmi hmj hi h
          have he : s i+s j=0 := by
            cases ha : color i <;> cases hb : color j <;> simp [s,hmi,hmj,ha,hb] at hcl ⊢
          have hh : x+s i+(y+s j)=x+y := by omega
          rw [hh]
        · have he : M.m j=1 := by have := M.m_pos j; omega
          rw [show x+s i+(y+s j) = x+y+(s i+s j) by ring]
          exact M.periodic_of_fits R hA _ _ _ _ (Or.inr (by simp [he]))
      · have he : M.m i=1 := by have := M.m_pos i; omega
        rw [show x+s i+(y+s j) = x+y+(s i+s j) by ring]
        exact M.periodic_of_fits R hA _ _ _ _ (Or.inl (by simp [he]))
    · exact iff_of_false (fun hz=>h ⟨_,hz⟩) (fun hz=>h ⟨_,hz⟩)
  · obtain ⟨i,hi⟩ := hmove
    refine ⟨M.point i 0,?_⟩
    change M.move s (M.point i 0) ≠ _
    rw [M.move_point]
    intro he
    have hd := ((M.eq_iff ..).1 he).2
    have hnd : ¬ (M.m i:ℤ)∣1 := M.not_dvd_small i (by decide) (by exact_mod_cast hi)
    simp [s,hi] at hd
    split_ifs at hd <;> simp_all

theorem abstract_tf_pair [Fintype I] {A B : V→V→Prop}
    (hA : M.Fits R A 0) (hB : M.Fits R B 1)
    (hs : ∀ u v, A u v ↔ A v u) (ha : ∀ u, ¬ A u u) (hb : ∀ u, ¬ B u u)
    (hno : ¬ ∃ e : V≃V, ∀ u v, B u v ↔ A (e u) (e v)) :
    ∃ k : ℕ, 3≤k ∧ k%2=1 ∧
      ((HasTwo A k ∧ HasCycle B (2*k)) ∨ (HasTwo B k ∧ HasCycle A (2*k))) := by
  let Q := quotientGraph R (fun i=>M.m i%2=0) (M.symm_of_fits R hA hs)
  rcases coloring_or_odd_cycle Q with ⟨cl,hcl⟩|⟨k,hk,hodd,hk0,f,hf,he⟩
  · exact (hno (M.even_coloring_iso R hA hB (M.no_self_two R hA hB ha hb) cl
      (fun i j hi hj hn h=>hcl _ _ ⟨hi,hj,hn,h⟩))).elim
  · refine ⟨k,hk,hodd,M.even_cycle_pair R hA hB hodd f hf
      (fun i => (he i).1) (fun i => (he i).2.2.2)⟩

theorem abstract_asymm {A : V→V→Prop}
    (hA : M.Fits R A 0) (hs : ∀ u v, A u v ↔ A v u) (ha : ∀ u, ¬ A u u)
    (ho : ∀ i, M.m i%2=1) (hm : ∃ i, 1<M.m i)
    (hno : ¬ ∃ e : V≃V, (∀ u v, A u v ↔ A (e u) (e v)) ∧ ∃ v,e v≠v) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle A k ∧ HasCycle A (2*k) := by
  let Q := quotientGraph R (fun i=>1<M.m i) (M.symm_of_fits R hA hs)
  rcases coloring_or_odd_cycle Q with ⟨cl,hcl⟩|⟨k,hk,hodd,hk0,f,hf,he⟩
  · exact (hno (M.moved_coloring_auto R hA (M.no_self_odd R hA ha ho) hm cl
      (fun i j hi hj hn h=>hcl _ _ ⟨hi,hj,hn,h⟩))).elim
  · refine ⟨k,hk,hodd,M.odd_cycle_both R hA hodd f hf
      (fun i => ⟨ho _,(he i).1⟩) (fun i => (he i).2.2.2)⟩

end OrbitModel

/-! ### 用有限置换的循环分解实现轨道模型。 -/

open Equiv Equiv.Perm

def Anti {V : Type} (A : V→V→Prop) (p : Equiv.Perm V) : Prop :=
  ∀ u v, A (p u) (p⁻¹ v) ↔ A u v

theorem anti_pow {V : Type} {A : V→V→Prop} {p : Equiv.Perm V} (h : Anti A p)
    (n : ℤ) (u v : V) : A ((p^n) u) ((p^(-n)) v) ↔ A u v := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n:ℤ)+1 = 1+n by ring, show -(1+(n:ℤ)) = -1+(-n) by ring]
    simp only [zpow_add,zpow_one,zpow_neg_one,mul_apply]
    exact (h _ _).trans ih
  | pred n ih =>
    rw [show -(n:ℤ)-1 = -1+(-n) by ring, show -(-1+(-(n:ℤ))) = 1+(-(-n)) by ring]
    simp only [zpow_add,zpow_one,zpow_neg_one,mul_apply]
    have hinv (x y : V) : A (p⁻¹ x) (p y) ↔ A x y := by
      simpa using (h (p⁻¹ x) (p y)).symm
    exact (hinv _ _).trans ih

abbrev OrbitIndex {V : Type} (p : Equiv.Perm V) := Quotient (Equiv.Perm.SameCycle.setoid p)

noncomputable def permM {V : Type} (p : Equiv.Perm V) (i : OrbitIndex p) : ℕ :=
    Function.minimalPeriod (fun x=>p x) i.out

theorem permM_dvd_order {V : Type} (p : Equiv.Perm V) (i : OrbitIndex p) :
    permM p i ∣ orderOf p := by
  have h : p ^ orderOf p • i.out = i.out := by rw [pow_orderOf_eq_one,one_smul]
  simpa [permM,Equiv.Perm.smul_def] using (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp h)

theorem permM_pos {V : Type} [Finite V] (p : Equiv.Perm V) (i : OrbitIndex p) : 0<permM p i := by
  have hd := permM_dvd_order p i
  have hp := orderOf_pos p
  by_contra hn
  have hz : permM p i=0 := by omega
  rw [hz,zero_dvd_iff] at hd
  omega

theorem zpow_eq_sub {V : Type} (p : Equiv.Perm V) (x y : ℤ) (v : V) :
    (p^x) v = (p^y) v ↔ (p^(x-y)) v = v := by
  constructor
  · intro h
    have hh := congrArg (fun a => (p^(-y)) a) h
    rw [← mul_apply,← zpow_add,←mul_apply,←zpow_add] at hh
    rw [show -y+x=x-y by ring,show -y+y=0 by ring,zpow_zero,one_apply] at hh
    exact hh
  · intro h
    have hh := congrArg (fun a => (p^y) a) h
    rw [← mul_apply,← zpow_add,show y+(x-y)=x by ring] at hh
    exact hh

noncomputable def permModel {V : Type} [Finite V] (p : Equiv.Perm V) :
    OrbitModel V (OrbitIndex p) where
  m := permM p
  m_pos := permM_pos p
  point i z := (p^z) i.out
  eq_iff i j x y := by
    constructor
    · intro h
      have hij : i=j := by
        have hsc : p.SameCycle i.out j.out := by
          have hi := Equiv.Perm.sameCycle_zpow_left (f:=p) (n:=x) (x:=i.out) (y:=j.out)
          have hj := Equiv.Perm.sameCycle_zpow_right (f:=p) (n:=y) (x:=(p^x) i.out) (y:=j.out)
          exact hi.mp (hj.mp (h.sameCycle p))
        have hh := Quotient.sound (s:=Equiv.Perm.SameCycle.setoid p) hsc
        simpa using hh
      subst j
      refine ⟨rfl,?_⟩
      have hh := (zpow_eq_sub p x y i.out).1 h
      have hsm : p^(x-y) • i.out = i.out := hh
      exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mp hsm
    · rintro ⟨rfl,hd⟩
      have hh : p^(x-y) • i.out = i.out := MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mpr hd
      exact (zpow_eq_sub p x y i.out).2 hh
  cover v := by
    let i : OrbitIndex p := Quotient.mk _ v
    have h : p.SameCycle i.out v := Quotient.exact (Quotient.out_eq i)
    obtain ⟨z,hz⟩ := h
    exact ⟨i,z,hz⟩

def permR {V : Type} (A : V→V→Prop) (p : Equiv.Perm V) (i j : OrbitIndex p) (z : ℤ) : Prop :=
    A i.out ((p^z) j.out)

theorem permFits {V : Type} [Finite V] {A : V→V→Prop} {p : Equiv.Perm V} (h : Anti A p) :
    (permModel p).Fits (permR A p) A 0 := by
  intro i j x y
  have hh := anti_pow h x i.out ((p^(x+y)) j.out)
  rw [←mul_apply,←zpow_add,show -x+(x+y)=y by ring] at hh
  simpa [permModel,permR] using hh

theorem permFitsTwist {V : Type} [Finite V] {A B : V→V→Prop} {p : Equiv.Perm V}
    (h : Anti A p) (hB : ∀ u v, B u v ↔ A u (p v)) :
    (permModel p).Fits (permR A p) B 1 := by
  intro i j x y
  rw [hB]
  have hh := permFits h i j x (y+1)
  simp only [permModel] at hh ⊢
  rw [zpow_add,zpow_one] at hh
  have hc : p ((p^y) j.out) = (p^y) (p j.out) := by
    rw [←mul_apply,←mul_apply, (Commute.self_zpow p y).eq]
  rw [hc]
  simpa [add_assoc] using hh

/-! ### 从 TF 同构得到反向作用在两个端点上的置换，再把提升的环送回原图。 -/

open Equiv Equiv.Perm SimpleGraph

def TFIso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ a b : V≃W, ∀ u v, G.Adj u v ↔ H.Adj (a u) (b v)

theorem no_moving_auto {V : Type} {G : SimpleGraph V} (ha : Asymmetric G) :
    ¬ ∃ e : V ≃ V, (∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)) ∧ ∃ v, e v ≠ v := by
  rintro ⟨e, he, v, hv⟩
  exact hv (ha { toEquiv := e, map_rel_iff' := fun {u v} => (he u v).symm } v)

def UnstableTF {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b : V≃V, a≠b ∧ ∀ u v, G.Adj u v ↔ G.Adj (a u) (b v)

theorem cycle_map {V W : Type} {A : V→V→Prop} {B : W→W→Prop}
    (e : V≃W) (h : ∀ u v, A u v ↔ B (e u) (e v)) {k : ℕ} :
    HasCycle A k → HasCycle B k := by
  rintro ⟨hk,f,hf,he⟩
  exact ⟨hk,e∘f,e.injective.comp hf,fun i=>(h _ _).1 (he i)⟩

theorem two_map {V W : Type} {A : V→V→Prop} {B : W→W→Prop}
    (e : V≃W) (h : ∀ u v, A u v ↔ B (e u) (e v)) {k : ℕ} :
    HasTwo A k → HasTwo B k := by
  rintro ⟨hk,f,g,⟨hf,hfe⟩,⟨hg,hge⟩,hfg⟩
  exact ⟨hk,e∘f,e∘g,⟨e.injective.comp hf,fun i=>(h _ _).1 (hfe i)⟩,
    ⟨e.injective.comp hg,fun i=>(h _ _).1 (hge i)⟩,fun i j he=>hfg i j (e.injective he)⟩

theorem tf_cousins {V W : Type} [Finite V] (G : SimpleGraph V) (H : SimpleGraph W)
    (h : TFIso G H) (hno : ¬ Nonempty (G ≃g H)) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧
      ((HasTwo G.Adj k ∧ HasCycle H.Adj (2*k)) ∨
      (HasTwo H.Adj k ∧ HasCycle G.Adj (2*k))) := by
  classical
  obtain ⟨a,b,hab⟩ := h
  let p : Perm V := a.trans b.symm
  let B := fun u v=>H.Adj (a u) (a v)
  have hB (u v : V) : B u v ↔ G.Adj u (p v) := by
    symm
    simpa [p,B] using hab u (p v)
  have hanti : Anti G.Adj p := by
    intro u v
    calc G.Adj (p u) (p⁻¹ v) ↔ G.Adj (p⁻¹ v) (p u) := G.adj_comm _ _
    _ ↔ B (p⁻¹ v) u := (hB _ _).symm
    _ ↔ B u (p⁻¹ v) := H.adj_comm _ _
    _ ↔ G.Adj u (p (p⁻¹ v)) := hB _ _
    _ ↔ G.Adj u v := by simp
  have hno' : ¬ ∃ e : V≃V, ∀ u v, B u v ↔ G.Adj (e u) (e v) := by
    rintro ⟨e,he⟩
    apply hno
    refine ⟨{ toEquiv := e.symm.trans a, map_rel_iff' := ?_ }⟩
    intro u v
    simpa [B] using he (e.symm u) (e.symm v)
  let _ : Fintype (OrbitIndex p) := Fintype.ofFinite _
  obtain ⟨k,hk,hodd,hk'⟩ := (permModel p).abstract_tf_pair (permR G.Adj p) (permFits hanti)
    (permFitsTwist hanti hB) (G.adj_comm) (fun v=>G.loopless.irrefl v)
    (fun v=>H.loopless.irrefl (a v)) hno'
  refine ⟨k,hk,hodd,?_⟩
  rcases hk' with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact Or.inl ⟨ha,cycle_map a (fun _ _=>Iff.rfl) hb⟩
  · exact Or.inr ⟨two_map a (fun _ _=>Iff.rfl) hb,ha⟩

theorem anti_nontrivial {V : Type} {G : SimpleGraph V}
    (h : UnstableTF G) : ∃ p : Perm V, p≠1 ∧ Anti G.Adj p := by
  obtain ⟨a,b,hn,hab⟩ := h
  let p : Perm V := b.symm.trans a
  refine ⟨p,?_,?_⟩
  · intro he
    apply hn
    ext v
    have hh := DFunLike.congr_fun he (b v)
    simpa [p] using hh
  · intro u v
    calc G.Adj (p u) (p⁻¹ v) ↔ G.Adj (b.symm u) (a.symm v) :=
      (hab _ _).symm
    _ ↔ G.Adj (a.symm v) (b.symm u) := G.adj_comm _ _
    _ ↔ G.Adj v u := by simpa using hab (a.symm v) (b.symm u)
    _ ↔ G.Adj u v := G.adj_comm _ _

theorem anti_order_odd {V : Type} [Finite V] {G : SimpleGraph V}
    (ha : Asymmetric G) {p : Perm V} (h : Anti G.Adj p) :
    orderOf p%2=1 := by
  by_contra hn
  have he : orderOf p%2=0 := by omega
  let t := orderOf p/2
  have hpos := orderOf_pos p
  have ht : 0<t := by omega
  have hlt : t<orderOf p := by omega
  have h2t : t+t=orderOf p := by omega
  have h2 : p^t * p^t = 1 := by rw [←pow_add,h2t,pow_orderOf_eq_one]
  have hinv : (p^t)⁻¹=p^t := inv_eq_of_mul_eq_one_left h2
  have hne : p^t≠1 := pow_ne_one_of_lt_orderOf (by omega) hlt
  apply no_moving_auto ha
  refine ⟨p^t,?_,?_⟩
  · intro u v
    have h' := anti_pow h (t:ℤ) u v
    rw [zpow_neg,zpow_natCast,hinv] at h'
    exact h'.symm
  · by_contra h
    push Not at h
    apply hne
    ext v
    simpa using h v

theorem permModel_moved {V : Type} [Finite V] {p : Perm V} (hn : p≠1) :
    ∃ i, 1<(permModel p).m i := by
  by_contra h
  push Not at h
  apply hn
  ext v
  obtain ⟨i,x,hv⟩ := (permModel p).cover v
  have hm : permM p i=1 := by
    have h' := h i
    have hp := permM_pos p i
    change permM p i ≤ 1 at h'
    omega
  have hfixed : p i.out=i.out := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hm
  rw [←hv]
  change p ((p^x) i.out) = (p^x) i.out
  rw [←mul_apply,(Commute.self_zpow p x).eq,mul_apply,hfixed]

theorem unstable_asymmetric {V : Type} [Finite V] (G : SimpleGraph V)
    (ha : Asymmetric G) (hu : UnstableTF G) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle G.Adj k ∧ HasCycle G.Adj (2*k) := by
  obtain ⟨p,hp,hanti⟩ := anti_nontrivial hu
  have ho := anti_order_odd ha hanti
  have hm (i : OrbitIndex p) : (permModel p).m i%2=1 := by
    change permM p i%2=1
    exact Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr ho) (permM_dvd_order p i))
  exact (permModel p).abstract_asymm (permR G.Adj p) (permFits hanti)
    (G.adj_comm) (fun v=>G.loopless.irrefl v) hm (permModel_moved hp) (no_moving_auto ha)

/-! ### 从双覆盖同构提取两种顶点标号

记录每个覆盖顶点是否被换层。该值沿边不变。若它处处相同，可以分别在两层上
读取双射。若它不恒定，连通性保证每个原顶点上方恰有一个点被换层，另一个
保留层号。此时按是否换层把同构分成两个原图同构。
-/

section Cover

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def swapFlag (e : CDC G ≃g CDC H) (x : V × Bool) : Bool :=
  Bool.xor x.2 (e x).2

theorem swapFlag_inverse (e : CDC G ≃g CDC H) (x : V × Bool) :
    swapFlag e.symm (e x) = swapFlag e x := by
  unfold swapFlag
  rw [e.symm_apply_apply, Bool.xor_comm]

theorem swapFlag_adj (e : CDC G ≃g CDC H) {x y : V × Bool} (h : (CDC G).Adj x y) :
    swapFlag e x = swapFlag e y := by
  have he : (CDC H).Adj (e x) (e y) := e.map_rel_iff.mpr h
  have aux (a b c d : Bool) (hab : a ≠ b) (hcd : c ≠ d) :
      Bool.xor a c = Bool.xor b d := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  exact aux _ _ _ _ h.2 he.2

def Uniform (e : CDC G ≃g CDC H) : Prop := ∃ d, ∀ x, swapFlag e x = d

theorem split_fiber (hG : G.Connected) (e : CDC G ≃g CDC H) (hn : ¬ Uniform e)
    (u : V) : swapFlag e (u, false) ≠ swapFlag e (u, true) := by
  intro hu
  apply hn
  refine ⟨swapFlag e (u, true), ?_⟩
  rintro ⟨v, b⟩
  obtain ⟨w⟩ := hG.preconnected v u
  induction w generalizing b with
  | nil => cases b <;> first | exact hu | rfl
  | @cons i j k hij w ih =>
    exact (swapFlag_adj e (x := (i,b)) (y := (j,!b)) ⟨hij, by simp⟩).trans (ih hu (!b))

theorem flag_projection (hG : G.Connected) (e : CDC G ≃g CDC H) (hn : ¬ Uniform e)
    (d : Bool) :
    ∃ f : V → W, (∀ x : V × Bool, swapFlag e x = d → f x.1 = (e x).1) ∧
      (∀ u, ∃ b, swapFlag e (u, b) = d) ∧
      (∀ u v, G.Adj u v → H.Adj (f u) (f v)) := by
  have ex (u : V) : ∃ b, swapFlag e (u, b) = d := by
    have aux (a b : Bool) (h : a ≠ b) : a = d ∨ b = d := by
      cases a <;> cases b <;> cases d <;> simp_all
    rcases aux _ _ (split_fiber hG e hn u) with hf | ht
    · exact ⟨false, hf⟩
    · exact ⟨true, ht⟩
  choose s hs using ex
  let f := fun u => (e (u, s u)).1
  have hf (x : V × Bool) (hx : swapFlag e x = d) : f x.1 = (e x).1 := by
    obtain ⟨u,b⟩ := x
    have h : swapFlag e (u, s u) = swapFlag e (u, b) := (hs u).trans hx.symm
    have hb : s u = b := by
      cases hsu : s u <;> cases b <;> rw [hsu] at h
      · exact (split_fiber hG e hn u h).elim
      · exact (split_fiber hG e hn u h.symm).elim
    change (e (u, s u)).1 = (e (u, b)).1
    rw [hb]
  refine ⟨f, hf, fun u => ⟨s u, hs u⟩, ?_⟩
  intro u v huv
  have h : (CDC G).Adj (u, s u) (v, !(s u)) := ⟨huv, by simp⟩
  have hv : swapFlag e (v, !(s u)) = d := (swapFlag_adj e h).symm.trans (hs u)
  have he : (CDC H).Adj (e (u, s u)) (e (v, !(s u))) := e.map_rel_iff.mpr h
  have eqv : f v = (e (v, !(s u))).1 := hf _ hv
  rw [eqv]
  exact he.1

theorem split_iso (hG : G.Connected) (hH : H.Connected) (e : CDC G ≃g CDC H)
    (hn : ¬ Uniform e) (d : Bool) :
    ∃ a : G ≃g H, ∀ x : V × Bool, swapFlag e x = d → a x.1 = (e x).1 := by
  have hn' : ¬ Uniform e.symm := by
    rintro ⟨c, hc⟩
    exact hn ⟨c, fun x => (swapFlag_inverse e x).symm.trans (hc (e x))⟩
  obtain ⟨f, hf, fx, fm⟩ := flag_projection hG e hn d
  obtain ⟨g, hg, gx, gm⟩ := flag_projection hH e.symm hn' d
  have leftInv (u : V) : g (f u) = u := by
    obtain ⟨b, hb⟩ := fx u
    have h : f u = (e (u,b)).1 := hf _ hb
    rw [h, hg _ ((swapFlag_inverse e _).trans hb), e.symm_apply_apply]
  have rightInv (v : W) : f (g v) = v := by
    obtain ⟨b, hb⟩ := gx v
    have h : g v = (e.symm (v,b)).1 := hg _ hb
    have h' : swapFlag e (e.symm (v,b)) = d := by
      rw [← swapFlag_inverse e, e.apply_symm_apply]
      exact hb
    rw [h, hf _ h', e.apply_symm_apply]
  let a : V ≃ W := ⟨f, g, leftInv, rightInv⟩
  refine ⟨{ toEquiv := a, map_rel_iff' := ?_ }, hf⟩
  intro u v
  change H.Adj (f u) (f v) ↔ G.Adj u v
  refine ⟨fun h => ?_, fm u v⟩
  simpa only [leftInv] using gm _ _ h

theorem uniform_sheets (e : CDC G ≃g CDC H) (hu : Uniform e) :
    ∃ (a b : V ≃ W) (d : Bool), (∀ u v, G.Adj u v ↔ H.Adj (a u) (b v)) ∧
      ∀ u, e (u, false) = (a u, d) ∧ e (u, true) = (b u, !d) := by
  obtain ⟨d, hd⟩ := hu
  have sheet (u : V) (i : Bool) : (e (u,i)).2 = Bool.xor i d := by
    have h : Bool.xor i (e (u,i)).2 = d := hd (u,i)
    rw [← h]
    cases i <;> simp
  have bij (i : Bool) : Function.Bijective (fun u => (e (u,i)).1) := by
    constructor
    · intro u v h
      have he : e (u,i) = e (v,i) :=
        Prod.ext h ((sheet u i).trans (sheet v i).symm)
      exact congrArg Prod.fst (e.injective he)
    · intro w
      obtain ⟨⟨v,j⟩, hj⟩ := e.surjective (w, Bool.xor i d)
      have he : Bool.xor j d = Bool.xor i d :=
        (sheet v j).symm.trans (congrArg Prod.snd hj)
      have hji : j = i := by cases d <;> simpa using he
      subst j
      exact ⟨v, congrArg Prod.fst hj⟩
  let a := Equiv.ofBijective _ (bij false)
  let b := Equiv.ofBijective _ (bij true)
  have hh (u : V) : e (u,false) = (a u,d) ∧ e (u,true) = (b u,!d) := by
    exact ⟨Prod.ext rfl (by simpa using sheet u false),
           Prod.ext rfl (by simpa using sheet u true)⟩
  refine ⟨a, b, d, ?_, hh⟩
  intro u v
  have h : (CDC G).Adj (u,false) (v,true) ↔ (CDC H).Adj (e (u,false)) (e (v,true)) :=
    e.map_rel_iff.symm
  rw [(hh u).1, (hh v).2] at h
  simpa [CDC] using h

theorem cover_to_tf (hG : G.Connected) (hH : H.Connected) (e : CDC G ≃g CDC H)
    (hno : ¬ Nonempty (G ≃g H)) : TFIso G H := by
  by_cases h : Uniform e
  · obtain ⟨a, b, _, hab, _⟩ := uniform_sheets e h
    exact ⟨a, b, hab⟩
  · obtain ⟨a, _⟩ := split_iso hG hH e h false
    exact (hno ⟨a⟩).elim

theorem unstable_to_tf (hG : G.Connected) (hu : Unstable G) (ha : Asymmetric G) :
    UnstableTF G := by
  obtain ⟨e, he⟩ := hu
  have h : Uniform e := by
    by_contra hn
    have fixes (x : V × Bool) : (e x).1 = x.1 := by
      obtain ⟨a, h⟩ := split_iso hG hG e hn (swapFlag e x)
      exact (h x rfl).symm.trans (ha a x.1)
    obtain ⟨u⟩ := hG.nonempty
    have h₁ : (e (u,false)).1 = (e (u,true)).1 :=
      (fixes (u,false)).trans (fixes (u,true)).symm
    have h₂ : (e (u,false)).2 ≠ (e (u,true)).2 := by
      intro hh
      have eq := e.injective (Prod.ext h₁ hh)
      simp at eq
    apply split_fiber hG e hn u
    change Bool.xor false (e (u,false)).2 = Bool.xor true (e (u,true)).2
    cases hf : (e (u,false)).2 <;> cases ht : (e (u,true)).2 <;> simp_all
  obtain ⟨a, b, d, hab, hd⟩ := uniform_sheets e h
  refine ⟨a, b, ?_, hab⟩
  intro eq
  subst b
  apply he
  refine ⟨{ toEquiv := a, map_rel_iff' := fun {u v} => (hab u v).symm }, d, ?_⟩
  intro u i
  change e (u, i) = (a u, Bool.xor i d)
  cases i
  · simpa using (hd u).1
  · simpa using (hd u).2

end Cover

end OMA.S_arxiv_2603_27559_c2

open OMA.S_arxiv_2603_27559_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_27559_c2.main := by
  constructor
  · rintro V W _ _ G H hG hH hno ⟨e⟩
    obtain ⟨k, hk, hodd, hcycles⟩ := tf_cousins G H (cover_to_tf hG hH e hno) hno
    exact ⟨k, hk, Nat.odd_iff.mpr hodd, hcycles⟩
  · intro V _ G hG hu ha
    obtain ⟨k, hk, hodd, hcycles⟩ := unstable_asymmetric G ha (unstable_to_tf hG hu ha)
    exact ⟨k, hk, Nat.odd_iff.mpr hodd, hcycles⟩
