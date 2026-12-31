import OMAStatements.S_mo_262258_c2

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_262258_c2

def srt {n : ℕ} (u v : Fin n) : {p : Fin n × Fin n // p.1 ≤ p.2} :=
  if h : u ≤ v then ⟨(u, v), h⟩ else ⟨(v, u), (not_le.mp h).le⟩

def cc {n : ℕ} (u v : Fin n) (z : ℂ) : ℂ := if u ≤ v then z else star z

lemma srt_sym2 {n : ℕ} (u v : Fin n) : s((srt u v).1.1, (srt u v).1.2) = s(u, v) := by
  unfold srt
  by_cases h : u ≤ v
  · simp [h]
  · simp [h, Sym2.eq_swap]

lemma entry {Ω : Type*} {n : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (herm : ∀ i j ω, x j i ω = star (x i j ω)) (u v : Fin n) (ω : Ω) :
    x u v ω = cc u v (x (srt u v).1.1 (srt u v).1.2 ω) := by
  unfold srt cc
  by_cases h : u ≤ v
  · simp [h]
  · simp only [h, dite_false, if_false]
    rw [herm v u ω]

lemma cc_meas {n : ℕ} (u v : Fin n) : Measurable (cc u v) := by
  unfold cc
  split_ifs
  · exact measurable_id
  · exact continuous_star.measurable

lemma walk_eq {Ω : Type*} {n k : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (herm : ∀ i j ω, x j i ω = star (x i j ω)) (a : Fin k → Fin n)
    (S : Finset {p : Fin n × Fin n // p.1 ≤ p.2})
    (hS : ∀ i, srt (a i) (a (nextStep i)) ∈ S) :
    ∃ G : (S → ℂ) → ℝ, Measurable G ∧
      ∀ ω, walk x a ω = G (fun p : S => x p.1.1.1 p.1.1.2 ω) := by
  classical
  let ext : (S → ℂ) → {p : Fin n × Fin n // p.1 ≤ p.2} → ℂ :=
    fun g p => if h : p ∈ S then g ⟨p, h⟩ else 0
  have hext : ∀ q, Measurable (fun g : S → ℂ => ext g q) := by
    intro q
    by_cases hq : q ∈ S
    · simp only [ext, hq, dite_true]
      exact measurable_pi_apply _
    · simp only [ext, hq, dite_false]
      exact measurable_const
  refine ⟨fun g => (∏ i, cc (a i) (a (nextStep i)) (ext g (srt (a i) (a (nextStep i))))).re,
    ?_, ?_⟩
  · refine Complex.measurable_re.comp (Finset.measurable_prod _ fun i _ => ?_)
    exact (cc_meas _ _).comp (hext _)
  · intro ω
    unfold walk
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [entry x herm (a i) (a (nextStep i)) ω]
    simp [ext, hS i]

theorem indep_of_disj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (herm : ∀ i j ω, x j i ω = star (x i j ω)) (hmeas : ∀ i j, Measurable (x i j))
    (hind : iIndepFun (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} => x p.1.1 p.1.2) μ)
    {k : ℕ} (a b : Fin k → Fin n) (hd : Disjoint (edges a) (edges b)) :
    IndepFun (walk x a) (walk x b) μ := by
  classical
  let Sa : Finset {p : Fin n × Fin n // p.1 ≤ p.2} :=
    Finset.univ.filter (fun p => s(p.1.1, p.1.2) ∈ edges a)
  let Sb : Finset {p : Fin n × Fin n // p.1 ≤ p.2} :=
    Finset.univ.filter (fun p => s(p.1.1, p.1.2) ∈ edges b)
  have hSa : ∀ i, srt (a i) (a (nextStep i)) ∈ Sa := by
    intro i
    simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, srt_sym2]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hSb : ∀ i, srt (b i) (b (nextStep i)) ∈ Sb := by
    intro i
    simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and, srt_sym2]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hdisj : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hpa hpb
    exact Finset.disjoint_left.mp hd hpa hpb
  have hI := hind.indepFun_finset Sa Sb hdisj (fun p => hmeas _ _)
  obtain ⟨Ga, hGa, hwa⟩ := walk_eq x herm a Sa hSa
  obtain ⟨Gb, hGb, hwb⟩ := walk_eq x herm b Sb hSb
  have ea : walk x a = Ga ∘ (fun ω (p : Sa) => x p.1.1.1 p.1.1.2 ω) := funext hwa
  have eb : walk x b = Gb ∘ (fun ω (p : Sb) => x p.1.1.1 p.1.1.2 ω) := funext hwb
  rw [ea, eb]
  exact hI.comp hGa hGb

end OMA.S_mo_262258_c2

open OMA.S_mo_262258_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_262258_c2.main := by
  classical
  intro Ω _ μ _ n x herm hmeas hind k _ hL2
  have hsum : MemLp (fun ω => ∑ w : Fin k → Fin n, walk x w ω) 2 μ := by
    have := memLp_finsetSum' (Finset.univ : Finset (Fin k → Fin n)) (fun w _ => hL2 w)
    convert this using 1
    ext ω; simp
  have h1 : variance (fun ω => ∑ w : Fin k → Fin n, walk x w ω) μ =
      covariance (fun ω => ∑ w : Fin k → Fin n, walk x w ω)
        (fun ω => ∑ w : Fin k → Fin n, walk x w ω) μ :=
    (covariance_self hsum.aemeasurable).symm
  rw [h1, covariance_fun_sum_fun_sum hL2 hL2]
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  refine Finset.sum_filter_of_ne fun b _ hne => ?_
  intro hd
  exact hne (IndepFun.covariance_eq_zero
    (indep_of_disj μ x herm hmeas hind a b hd) (hL2 a) (hL2 b))
