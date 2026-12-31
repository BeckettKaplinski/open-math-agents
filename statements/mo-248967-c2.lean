-- corrects: mo-248967
import Mathlib

/-!
MathOverflow 248967. 组合物种限制偏序上的零和问题。
https://mathoverflow.net/questions/248967

把带限制的物种写成有限集与单射上的反变函子。沿子集的包含映射拉回就是限制，
沿双射的逆拉回就是重标号。给出有限枚举和判等，以便直接执行消元。
-/
namespace OMA.S_mo_248967_c2

structure Species where
  obj : (I : Type) → [Finite I] → Type
  enum : ∀ (I : Type) [Finite I], Fintype (obj I)
  eqDec : ∀ (I : Type) [Finite I], DecidableEq (obj I)
  pull : ∀ {S I : Type} [Finite S] [Finite I], (S ↪ I) → obj I → obj S
  pull_id : ∀ {I : Type} [Finite I] (z : obj I), pull (Function.Embedding.refl I) z = z
  pull_comp : ∀ {T S I : Type} [Finite T] [Finite S] [Finite I]
    (e : T ↪ S) (f : S ↪ I) (z : obj I), pull e (pull f z) = pull (e.trans f) z

instance (P : Species) (I : Type) [Finite I] : Fintype (P.obj I) := P.enum I
instance (P : Species) (I : Type) [Finite I] : DecidableEq (P.obj I) := P.eqDec I

/-! 列是全支集上的结构。每个真子集上的每个结构给出一行，系数记录限制关系。 -/
abbrev ProperRow (P : Species) (I : Type) [Finite I] :=
  Σ S : {S : Set I // S ≠ Set.univ}, P.obj {j : I // j ∈ S.val}

abbrev Deletion (P : Species) (I : Type) [Finite I] :=
  Σ i : I, P.obj {j : I // j ≠ i}

def incidence (P : Species) (I R : Type) [Finite I] [CommRing R] :
    Matrix (ProperRow P I) (P.obj I) R :=
  fun r z => if P.pull (Function.Embedding.subtype (fun j : I => j ∈ r.1.val)) z = r.2 then 1 else 0

def deletions (P : Species) (I R : Type) [Finite I] [CommRing R] :
    Matrix (Deletion P I) (P.obj I) R :=
  fun r z => if P.pull (Function.Embedding.subtype (fun j => j ≠ r.1)) z = r.2 then 1 else 0

/-! 从标准基开始，按列表从右到左处理删点方程。每步选列序中第一个
在该方程上取非零值的向量，用它消去所有向量在此行的值，包括它自己。 -/
def eliminate {Z K : Type} [Field K] [DecidableEq K] (cols : List Z)
    (f : (Z → K) →ₗ[K] K) (v : Z → Z → K) : Z → Z → K :=
  match cols.find? (fun j => decide (f (v j) ≠ 0)) with
  | none => v
  | some p => fun j => v j - (f (v j) / f (v p)) • v p

def sweep {Z D K : Type} [DecidableEq Z] [Field K] [DecidableEq K]
    (cols : List Z) (rows : List D) (f : D → (Z → K) →ₗ[K] K) : Z → Z → K :=
  rows.foldr (fun r v => eliminate cols (f r) v) (fun j => Pi.single j 1)

def vectors (P : Species) (I K : Type) [Finite I] [Field K] [DecidableEq K]
    (cols : List (P.obj I)) (rows : List (Deletion P I)) : P.obj I → P.obj I → K :=
  sweep cols rows (fun r => (LinearMap.proj r).comp (deletions P I K).mulVecLin)

def survivors {Z K : Type} [Fintype Z] [Field K] [DecidableEq K] (v : Z → Z → K) : Finset Z :=
  Finset.univ.filter (fun i => v i i ≠ 0)

/-! 所有真子集方程等价于删点方程。任取覆盖全部列、全部删点行的枚举，
算法给出原矩阵的秩、解空间维数、基向量及每个解在该基下的坐标。 -/
theorem main : ∀ (P : Species) (I : Type) [Finite I],
    (∀ (R : Type) [CommRing R],
      LinearMap.ker (incidence P I R).mulVecLin = LinearMap.ker (deletions P I R).mulVecLin) ∧
    ∀ (K : Type) [Field K] [DecidableEq K]
      (cols : List (P.obj I)) (rows : List (Deletion P I)),
      (∀ z, z ∈ cols) → (∀ r, r ∈ rows) →
      let v := vectors P I K cols rows
      let s := survivors v
      let sol := LinearMap.ker (incidence P I K).mulVecLin
      (incidence P I K).rank = Fintype.card (P.obj I) - s.card ∧
      Module.finrank K sol = s.card ∧
      LinearIndependent K (fun i : s => v i.val) ∧
      Submodule.span K (Set.range (fun i : s => v i.val)) = sol ∧
      ∀ μ ∈ sol, μ = ∑ i : s, μ i.val • v i.val := by sorry

end OMA.S_mo_248967_c2
