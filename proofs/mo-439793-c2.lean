import OMAStatements.S_mo_439793_c2

open OMA.S_mo_439793_c2

namespace SparkSampling

variable {F : Type} [Field F] {m n k : ℕ}

/- 等大的纤维将随机串分解为合格矩阵和一个共同的重数下标。 -/
private lemma output_card_dvd {b s t : ℕ}
    {M : Fin b → Turing.TM0.Machine (Symbol F) (Fin (s + 1))}
    (h : Samples M m n k t) : Nat.card (Valid F m n k) ∣ b ^ t := by
  obtain ⟨out, _, c, _, hc⟩ := h
  let fibers : ∀ A, {r // out r = A} ≃ Fin c :=
    fun A => Finite.equivFinOfCardEq (hc A)
  have e := (Equiv.sigmaFiberEquiv out).symm.trans (Equiv.sigmaEquivProdOfEquiv fibers)
  have hcard := Nat.card_congr e
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_prod, Nat.card_fin] at hcard
  exact ⟨c, hcard⟩

/- 自由作用下，Burnside 等价左边的所有不动点都来自单位元。 -/
private lemma free_card_dvd (G X : Type) [Group G] [MulAction G X]
    (free : ∀ (g : G) (x : X), g • x = x → g = 1) : Nat.card G ∣ Nat.card X := by
  let e : X ≃ Σ g : G, MulAction.fixedBy X g :=
    { toFun := fun x => ⟨1, x, one_smul G x⟩
      invFun := fun z => z.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨g, x, hx⟩
        have hg := free g x hx
        subst g
        rfl }
  rw [Nat.card_congr (e.trans (MulAction.sigmaFixedByEquivOrbitsProdGroup G X)), Nat.card_prod]
  exact dvd_mul_left _ _

/- 任意两个不同下标都可以同时放入一个 k 元组。 -/
private lemma distinct_cols (A : Valid F m n k) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Function.Injective A.val.col := by
  intro i j hij
  by_contra hne
  let pair : Fin 2 → Fin n := ![i, j]
  have hp : Function.Injective pair := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [pair, hne, Ne.symm hne]
  let a := Fin.castLEEmb hk
  let b := Fin.castLEEmb hkn
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (b ∘ a) pair
    (b.injective.comp a.injective) hp
  have hinj : Function.Injective (fun t => A.val.col (σ (b (a t)))) :=
    (A.property (b.trans σ.toEmbedding)).injective.comp a.injective
  have eq : (0 : Fin 2) = 1 := by
    apply hinj
    change A.val.col (σ ((b ∘ a) 0)) = A.val.col (σ ((b ∘ a) 1))
    rw [hσ, hσ]
    exact hij
  exact zero_ne_one eq

private abbrev permuteColumns (F : Type) [Field F] (m n k : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Valid F m n k) where
  smul σ A := ⟨Matrix.of fun i j => A.val i (σ.symm j),
    fun e => A.property (e.trans σ.symm.toEmbedding)⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/- 因此，在任何可行输入上，只要 2 ≤ k ≤ n，n! 就必须整除随机串总数。 -/
private lemma factorial_dvd {b s t : ℕ}
    {M : Fin b → Turing.TM0.Machine (Symbol F) (Fin (s + 1))}
    (h : Samples M m n k t) (hk : 2 ≤ k) (hkn : k ≤ n) :
    n.factorial ∣ b ^ t := by
  let _ := permuteColumns F m n k
  have hf : ∀ (σ : Equiv.Perm (Fin n)) (A : Valid F m n k), σ • A = A → σ = 1 := by
    intro σ A hσ
    apply Equiv.ext
    intro j
    have hj : σ.symm j = j :=
      distinct_cols A hk hkn (congrArg (fun B : Valid F m n k => B.val.col j) hσ)
    exact (σ.symm_apply_eq.mp hj).symm
  have hd := free_card_dvd _ _ hf
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hd
  exact hd.trans (output_card_dvd h)

/- 取 m 个标准基向量，另加它们的和的相反数。若 m 列有线性关系，
在遗漏的坐标补零。逐行比较得到所有系数相等，故它们全为零。 -/
private lemma feasible (F : Type) [Field F] (m : ℕ) :
    Nonempty (Valid F m (m + 1) m) := by
  let A : Matrix (Fin m) (Fin (m + 1)) F := Matrix.of fun i j =>
    (if j = i.castSucc then 1 else 0) - (if j = Fin.last m then 1 else 0)
  refine ⟨A, fun e => Fintype.linearIndependent_iff.mpr ?_⟩
  intro g hg j
  let u : Fin (m + 1) → F := fun l => ∑ z, if e z = l then g z else 0
  have same (l : Fin (m + 1)) : u l = u (Fin.last m) := by
    cases l using Fin.lastCases with
    | last => rfl
    | cast i =>
      have row := congrFun hg i
      change (∑ z, g z • A.col (e z)) i = (0 : Fin m → F) i at row
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, A,
        Matrix.of_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Pi.zero_apply] at row
      exact sub_eq_zero.mp row
  have missing : ¬ Function.Surjective e := by
    intro hs
    have h := Fintype.card_le_of_surjective e hs
    simp at h
  simp only [Function.Surjective, not_forall, not_exists] at missing
  obtain ⟨l, hl⟩ := missing
  have hz : u l = 0 := Finset.sum_eq_zero fun z _ => if_neg (hl z)
  have hj : u (e j) = g j := by simp [u, e.injective.eq_iff]
  exact hj.symm.trans ((same (e j)).trans ((same l).symm.trans hz))

private lemma no_sampler (F : Type) [Field F] : ¬ HasPolySampler F := by
  rintro ⟨b, s, C, d, M, hb, sample⟩
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (b + 2)
  let m := p - 1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have h := sample m (m + 1) m (by omega) (by omega) (by omega) (feasible F m)
  have hd := factorial_dvd h hm (Nat.le_succ m)
  have hp' : p ∣ (m + 1).factorial := Nat.dvd_factorial hp.pos (by dsimp [m]; omega)
  have hpb := hp.dvd_of_dvd_pow (hp'.trans hd)
  exact (not_le.mpr (by omega : b < p)) (Nat.le_of_dvd hb hpb)

/- 当 k ≤ n 时，固定一个可行矩阵，用不同非零标量作整体伸缩。
当 k > n 时，每个常值矩阵都可行。 -/
private lemma infinite_valid [Infinite F] (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (A : Valid F m n k) : Infinite (Valid F m n k) := by
  by_cases hkn : k ≤ n
  · let S := ({0} : Set F)ᶜ
    have : Infinite S := Set.infinite_coe_iff.mpr (Set.finite_singleton 0).infinite_compl
    let scale : S → Valid F m n k := fun a =>
      ⟨a.val • A.val, fun e => (A.property e).units_smul (fun _ => Units.mk0 a.val a.property)⟩
    refine Infinite.of_injective scale ?_
    intro a b hab
    let e := Fin.castLEEmb hkn
    let j : Fin k := ⟨0, hk⟩
    apply Subtype.ext
    apply (A.property e).smul_left_injective j
    exact congrArg (fun B : Valid F m n k => B.val.col (e j)) hab
  · let const : F → Valid F m n k := fun a =>
      ⟨Matrix.of fun _ _ => a, fun e => by
        have h := Fintype.card_le_of_injective e e.injective
        simp only [Fintype.card_fin] at h
        exact (hkn h).elim⟩
    refine Infinite.of_injective const ?_
    intro a b hab
    exact congrArg (fun B : Valid F m n k => B.val ⟨0, hm⟩ ⟨0, hn⟩) hab

private lemma no_uniform (X : Type) [Infinite X] :
    ¬ ∃ μ : PMF X, ∀ x y, μ x = μ y := by
  rintro ⟨μ, hu⟩
  obtain ⟨x, hx⟩ := μ.support_nonempty
  have hpos := (μ.mem_support_iff x).mp hx
  apply μ.tsum_coe_ne_top
  calc
    ∑' y, μ y = ∑' _ : X, μ x := tsum_congr fun y => hu y x
    _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hpos

end SparkSampling

theorem OMA.solution : type_of% @OMA.S_mo_439793_c2.main := by
  intro F inst
  refine ⟨SparkSampling.no_sampler F, ?_⟩
  rintro hF m n k hm hn hk ⟨A⟩
  have := SparkSampling.infinite_valid hm hn hk A
  exact SparkSampling.no_uniform (Valid F m n k)
