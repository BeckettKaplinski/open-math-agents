import OMAStatements.S_e_erdos_girth

/-
Reduction e-erdos-girth.R2 of Erdős girth conjecture (lower bound for spanners)
Credit: @granaria

Strategy (Erdős 1965 Bipartite Max-Cut + Erdős 1959 Even-Cycle Alteration):
- H1: Every finite graph G on Fin n admits a subgraph H ≤ G with girth ≥ 2k + 2
  such that |E(G)| ≤ 2 |E(H)| + 2 |S_even(G, 2k)|, where S_even(G, 2k) counts
  distinct edge-sets of even cycles of length ≤ 2k in G.
- H2: For every k ≥ 1 there exist c > 0 and N such that every n ≥ N admits a
  graph G on Fin n with ≥ c * n^(1 + 1/k) edges and at most |E(G)| / 4 even
  cycles of length ≤ 2k (with no restriction on odd cycles).
- main: Applies H1 to each witness G from H2, obtaining girth ≥ 2k + 2 and
  |E(H)| ≥ (c / 4) * n^(1 + 1/k).
-/

namespace OMA.R_e_erdos_girth_R2

def H1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (((2 * k + 2 : ℕ)) : ℕ∞) ≤ H.egirth ∧
      G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard +
        2 * {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : G.Walk a a),
          w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    4 * {F : Finset (Sym2 (Fin n)) | ∃ (a : Fin n) (w : G.Walk a a),
      w.IsCycle ∧ Even w.length ∧ w.length ≤ 2 * k ∧ w.edges.toFinset = F}.ncard ≤
      G.edgeSet.ncard ∧
    c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeSet.ncard : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_e_erdos_girth.main := by
  intro h1 h2 k hk
  obtain ⟨c, hc, N, hN⟩ := h2 k hk
  refine ⟨c / 4, by positivity, N, fun n hn => ?_⟩
  obtain ⟨G, hS, hE⟩ := hN n hn
  obtain ⟨H, _, hgirth, hcard⟩ := h1 n k G
  refine ⟨H, hgirth, ?_⟩
  have hGH : G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard := by omega
  have hGH_real : (G.edgeSet.ncard : ℝ) ≤ 4 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hGH
  linarith

end OMA.R_e_erdos_girth_R2
