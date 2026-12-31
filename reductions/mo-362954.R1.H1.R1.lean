import OMAReductions.R_mo_362954_R1

-- Reduction mo-362954.R1.H1.R1 of step mo-362954.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_362954_R1_H1_R1
open OMA.S_mo_362954 SimpleGraph

/-- In a triangle based at layer k, transport between the two outer vertices.
Only the root, not the common predecessor, must be fixed. -/
def H1 : Prop :=
  ∃ t : ℕ, ∀ k ≥ t, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    KDistTrans G k → ∀ r u x y, G.dist r u = k →
    G.Adj u x → G.Adj u y → G.dist r x = k+1 → G.dist r y = k+1 →
    G.Adj x y → ∃ f : G ≃g G, f r = r ∧ f x = y

/-- The open wedge case, where the outer vertices have distance two. -/
def H2 : Prop :=
  ∃ t : ℕ, ∀ k ≥ t, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    KDistTrans G k → ∀ r u x y, G.dist r u = k →
    G.Adj u x → G.Adj u y → G.dist r x = k+1 → G.dist r y = k+1 →
    x ≠ y → ¬G.Adj x y → ∃ f : G ≃g G, f r = r ∧ f x = y

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma predecessor (hc : G.Connected) (a b : Fin n) {k : ℕ}
    (h : G.dist a b = k+1) : ∃ u, G.dist a u = k ∧ G.Adj u b := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist b a
  rw [dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ u _ e q =>
    refine ⟨u, ?_, e.symm⟩
    rw [Walk.length_cons] at hp
    have hq : G.dist a u ≤ q.length := dist_comm.trans_le (dist_le q)
    have ht : G.dist a b ≤ G.dist a u + G.dist u b := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e.symm] at ht
    omega

lemma preserve (hc : G.Connected) (f : G ≃g G) (a b : Fin n) :
    G.dist (f a) (f b) = G.dist a b := by
  have le (g : G ≃g G) (u v : Fin n) : G.dist (g u) (g v) ≤ G.dist u v := by
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    rw [← hp, ← Walk.length_map g.toHom]
    exact dist_le _
  exact le_antisymm (le f a b) (by simpa using le f.symm (f a) (f b))

theorem main : H1 → H2 → OMA.R_mo_362954_R1.H1 := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩
  let K := 2 * (s + t)
  refine ⟨K, by unfold K; omega, ?_⟩
  intro n G hc hK
  have allLevels (m : ℕ) : KDistTrans G (K + m) := by
    induction m with
    | zero => exact hK
    | succ m ih =>
      let k := K + m
      have sk : s ≤ k := by unfold k K; omega
      have tk : t ≤ k := by unfold k K; omega
      intro a b c d bound eq
      by_cases small : G.dist a b ≤ k
      · exact ih a b c d small eq
      have ab : G.dist a b = k + 1 := by change G.dist a b ≤ k + 1 at bound; omega
      have cd := eq.symm.trans ab
      obtain ⟨u, au, ub⟩ := predecessor hc a b ab
      obtain ⟨v, cv, vd⟩ := predecessor hc c d cd
      obtain ⟨f, fa, fu⟩ := ih a u c v au.le (au.trans cv.symm)
      have vb : G.Adj v (f b) := fu ▸ (f.map_adj_iff.mpr ub)
      have cb : G.dist c (f b) = k+1 := by rw [← fa, preserve hc, ab]
      by_cases same : f b = d
      · exact ⟨f, fa, same⟩
      have localMove : ∃ g : G ≃g G, g c = c ∧ g (f b) = d := by
        by_cases adj : G.Adj (f b) d
        · exact hs k sk n G hc ih c v (f b) d cv vb vd cb cd adj
        · exact ht k tk n G hc ih c v (f b) d cv vb vd cb cd same adj
      obtain ⟨g, gc, gb⟩ := localMove
      exact ⟨RelIso.trans f g, (congrArg g fa).trans gc, gb⟩
  intro a b c d eq
  exact allLevels (G.dist a b) a b c d (by omega) eq

end OMA.R_mo_362954_R1_H1_R1
