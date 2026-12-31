import OMAReductions.R_mo_362954_R2
import Mathlib

open OMA.S_mo_362954 SimpleGraph OMA.R_mo_362954_R2

theorem OMA.solution : OMA.R_mo_362954_R2.H2 := by
  unfold OMA.R_mo_362954_R2.H2
  intro n G hc arc far R er sep two
  classical
  obtain ⟨s, t, hst⟩ := far
  obtain ⟨v, htv, hsv⟩ := before hc (a := s) (b := t) (i := 2) hst
  obtain ⟨u, hvu, hsu⟩ := before hc (a := s) (b := v) (i := 1) hsv
  have su := dist_eq_one_iff_adj.mp hsu
  have htu : G.dist t u = 2 := by
    have h₁ := hc.dist_triangle (u := t) (v := v) (w := u)
    rw [dist_eq_one_iff_adj.mpr htv, dist_eq_one_iff_adj.mpr hvu] at h₁
    have h₂ := hc.dist_triangle (u := t) (v := u) (w := s)
    rw [dist_comm (u := t) (v := s), dist_eq_one_iff_adj.mpr su.symm] at h₂
    omega
  have force {a b c z : Fin n} (ab : G.Adj a b) (bz : G.Adj b z)
      (ac : G.dist a c = 2) (cz : G.Adj c z) : G.Adj a z := by
    have h := hc.dist_triangle (u := a) (v := b) (w := z)
    rw [dist_eq_one_iff_adj.mpr ab, dist_eq_one_iff_adj.mpr bz] at h
    have nr : ¬ R a z := fun r => sep c z cz (er.trans (er.symm (two a c ac)) r)
    have h₀ : G.dist a z ≠ 0 := by
      intro e
      have eq := hc.dist_eq_zero_iff.mp e
      exact nr (eq ▸ er.refl a)
    have h₂ : G.dist a z ≠ 2 := fun e => nr (two a z e)
    exact dist_eq_one_iff_adj.mp (by omega)
  have noCommon (z : Fin n) (uz : G.Adj u z) (vz : G.Adj v z) : False := by
    have sz := force su uz hsv vz
    have tz := force htv vz htu uz
    have h := hc.dist_triangle (u := s) (v := z) (w := t)
    rw [dist_eq_one_iff_adj.mpr sz, dist_eq_one_iff_adj.mpr tz.symm] at h
    omega
  have common {z a b : Fin n} (za : G.Adj z a) (zb : G.Adj z b) : R a b := by
    have h := hc.dist_triangle (u := a) (v := z) (w := b)
    rw [dist_eq_one_iff_adj.mpr za.symm, dist_eq_one_iff_adj.mpr zb] at h
    have h₁ : G.dist a b ≠ 1 := by
      intro e
      obtain ⟨σ, ha, hb⟩ := arc a b u v (by omega)
        (e.trans (dist_eq_one_iff_adj.mpr hvu.symm).symm)
      have ea := σ.map_adj_iff.mpr za.symm
      have eb := σ.map_adj_iff.mpr zb.symm
      rw [ha] at ea
      rw [hb] at eb
      exact noCommon (σ z) ea eb
    by_cases e : G.dist a b = 0
    · have eq := hc.dist_eq_zero_iff.mp e
      subst b
      exact er.refl _
    · exact two a b (by omega)
  have reach (a b : Fin n) (w : G.Walk a b) :
      ∀ c, G.Adj a c → R a b ∨ R c b := by
    induction w with
    | nil => exact fun _ _ => Or.inl (er.refl _)
    | cons e _ ih =>
      intro c h
      rcases ih _ e.symm with hp | ha
      · exact Or.inr (er.trans (common h e) hp)
      · exact Or.inl ha
  have cover (a : Fin n) : R s a ∨ R u a := reach s a (hc s a).some u su
  let color : Fin n → Bool := fun a => decide (R s a)
  have colors (a b : Fin n) : R a b ↔ color a = color b := by
    constructor
    · intro r
      have eq : R s a ↔ R s b := ⟨fun h => er.trans h r, fun h => er.trans h (er.symm r)⟩
      simp [color, eq]
    · intro e
      by_cases ha : R s a
      · have hb : R s b := by simpa [color, ha] using e.symm
        exact er.trans (er.symm ha) hb
      · have hb : ¬ R s b := by simpa [color, ha] using e.symm
        exact er.trans (er.symm ((cover a).resolve_left ha)) ((cover b).resolve_left hb)
  exact ⟨color, colors, fun a b h e => sep a b h ((colors a b).mpr e)⟩