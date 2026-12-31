import OMAStatements.S_mo_472243_c2

namespace OMA.S_mo_472243_c2

variable {H : Type} [Order.Frame H]

/- Intersect a stage with a covering family. This never selects
a global witness from a join. -/
private lemma onCover {ι : Type} {f : ι → H} {v t : H}
    (h : v ≤ ⨆ i, f i) (step : ∀ i, v ⊓ f i ≤ t) : v ≤ t := by
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq]
  exact iSup_le step

private lemma openLeft (q : ℚ) : OpenSet (H := H) (fun x => x.hi q) := by
  intro x
  refine (le_inf ((x.hiDom q).trans x.hasLo) le_rfl).trans ?_
  rw [iSup_inf_eq]
  refine iSup_le fun p => le_iSup₂_of_le p q (le_inf le_rfl ?_)
  exact le_iInf fun y => le_himp_iff.mpr (inf_le_right.trans inf_le_right)

private lemma openRight (p : ℚ) : OpenSet (H := H) (fun x => x.lo p) := by
  intro x
  refine (le_inf le_rfl ((x.loDom p).trans x.hasHi)).trans ?_
  rw [inf_iSup_eq]
  refine iSup_le fun q => le_iSup₂_of_le p q (le_inf le_rfl ?_)
  exact le_iInf fun y => le_himp_iff.mpr (inf_le_right.trans inf_le_left)

private def low (S : RealSet H) (w : H) (p : ℚ) : H :=
  w ⊓ Hits S (fun x => x.lo p)

private def high (S : RealSet H) (w : H) (q : ℚ) : H :=
  w ⊓ (⨆ r, ⨆ _ : r < q, Inside S (fun x => x.hi r))

variable {S : RealSet H} {w : H}

private lemma lowInhabited (h : w ≤ ⨆ x, S.mem x) : w ≤ ⨆ p, low S w p := by
  refine onCover h fun x => ?_
  refine onCover (inf_le_right.trans ((S.supported x).trans x.hasLo)) fun p => ?_
  apply le_iSup_of_le p
  rw [inf_assoc]
  exact inf_le_inf le_rfl (le_iSup (fun y => S.mem y ⊓ y.lo p) x)

private lemma boundHi (S : RealSet H) (b : Cut H) (r : ℚ) :
    Upper S b ⊓ b.hi r ≤ Inside S (fun x => x.hi r) := by
  apply le_himp_iff.mp
  unfold Upper
  exact inf_le_right.trans ((iInf_le _ r).trans inf_le_right)

private lemma highInhabited (h : w ≤ ⨆ b, Upper S b) : w ≤ ⨆ q, high S w q := by
  refine onCover h fun b => ?_
  have hd : w ⊓ Upper S b ≤ b.dom := inf_le_right.trans inf_le_left
  refine onCover (hd.trans b.hasHi) fun r => ?_
  obtain ⟨q, hrq⟩ := exists_gt r
  refine le_iSup_of_le q (le_inf (inf_le_left.trans inf_le_left) ?_)
  apply le_iSup₂_of_le r hrq
  exact (inf_le_inf inf_le_right le_rfl).trans (boundHi S b r)

private lemma lowDown {p q : ℚ} (h : p < q) : low S w q ≤ low S w p :=
  inf_le_inf le_rfl (iSup_mono fun x => inf_le_inf le_rfl (x.down h))

private lemma highUp {p q : ℚ} (h : p < q) : high S w p ≤ high S w q := by
  unfold high
  exact inf_le_inf le_rfl (iSup₂_le fun r hr => le_iSup₂_of_le r (hr.trans h) le_rfl)

private lemma lowRounded (S : RealSet H) (w : H) (p : ℚ) :
    low S w p ≤ ⨆ q, ⨆ _ : p < q, low S w q := by
  unfold low Hits
  rw [inf_iSup_eq]
  refine iSup_le fun x => ?_
  rw [← inf_assoc]
  refine (inf_le_inf le_rfl (x.roundLo p)).trans ?_
  rw [inf_iSup₂_eq]
  refine iSup₂_le fun q hpq => le_iSup₂_of_le q hpq ?_
  rw [inf_assoc]
  exact inf_le_inf le_rfl (le_iSup (fun y => S.mem y ⊓ y.lo q) x)

private lemma highRounded (S : RealSet H) (w : H) (q : ℚ) :
    high S w q ≤ ⨆ p, ⨆ _ : p < q, high S w p := by
  unfold high
  rw [inf_iSup₂_eq]
  refine iSup₂_le fun r hrq => ?_
  obtain ⟨p, hrp, hpq⟩ := exists_between hrq
  exact le_iSup₂_of_le p hpq (inf_le_inf le_rfl (le_iSup₂_of_le r hrp le_rfl))

private lemma separated {p q : ℚ} (h : q ≤ p) : low S w p ⊓ high S w q ≤ ⊥ := by
  unfold low high Hits
  refine (inf_le_inf inf_le_right inf_le_right).trans ?_
  rw [inf_iSup₂_eq]
  refine iSup₂_le fun r hrq => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun x => ?_
  refine le_trans (le_inf (inf_le_left.trans inf_le_right) ?_) (x.sep (hrq.le.trans h))
  exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (iInf_le _ x))).trans
    inf_himp_le

/- This is where the topological assumption supplies a genuine
frame disjunction for the new cut. -/
private lemma cutLocated (cov : TwoOpenCover S w) {p q : ℚ} (h : p < q) :
    w ≤ low S w p ⊔ high S w q := by
  obtain ⟨r, hpr, hrq⟩ := exists_between h
  have hc := cov _ _ (openLeft r) (openRight p) w le_rfl fun x =>
    inf_le_right.trans ((x.located hpr).trans (sup_comm _ _).le)
  refine (le_inf le_rfl hc).trans ?_
  rw [inf_sup_left]
  refine sup_le (le_trans ?_ le_sup_right) le_sup_left
  exact inf_le_inf le_rfl (le_iSup₂_of_le r hrq le_rfl)

private def supCut (hin : w ≤ ⨆ x, S.mem x) (hb : w ≤ ⨆ b, Upper S b)
    (cov : TwoOpenCover S w) : Cut H where
  dom := w
  lo := low S w
  hi := high S w
  loDom _ := inf_le_left
  hiDom _ := inf_le_left
  hasLo := lowInhabited hin
  hasHi := highInhabited hb
  down := lowDown
  up := highUp
  roundLo := lowRounded S w
  roundHi := highRounded S w
  sep := separated
  located := cutLocated cov

private lemma highInside (S : RealSet H) (w : H) (q : ℚ) :
    high S w q ≤ Inside S (fun x => x.hi q) := by
  unfold high Inside
  refine inf_le_right.trans (iSup₂_le fun r hrq => le_iInf fun x => ?_)
  apply le_himp_iff.mpr
  exact (inf_le_inf (iInf_le _ x) le_rfl).trans (himp_inf_le.trans (x.up hrq))

private lemma supUpper (hin : w ≤ ⨆ x, S.mem x) (hb : w ≤ ⨆ b, Upper S b)
    (cov : TwoOpenCover S w) : w ≤ Upper S (supCut hin hb cov) := by
  refine le_inf le_rfl (le_iInf fun q => le_inf ?_ ?_)
  · exact le_himp_iff.mpr le_rfl
  · exact le_himp_iff.mpr (inf_le_right.trans (highInside S w q))

/- A finite mesh converts rational lower witnesses into the explicit
positive-real error estimate. On each step, locatedness either advances
the lower endpoint by r/2 or supplies an interval of width r. -/
private lemma mesh (s : Cut H) {r : ℚ} (hr : 0 < r) (n : ℕ) (p : ℚ) :
    s.lo p ⊓ s.hi (p + n * (r / 2)) ≤ ⨆ a : ℚ, s.lo a ⊓ s.hi (a + r) := by
  induction n generalizing p with
  | zero =>
    refine le_iSup_of_le p (inf_le_inf le_rfl (s.up ?_))
    simpa using hr
  | succ n ih =>
    have he : p + ((n + 1 : ℕ) : ℚ) * (r / 2) = p + r / 2 + n * (r / 2) := by
      push_cast
      ring
    rw [he]
    have hs := s.located (show p + r / 2 < p + r by linarith)
    refine (le_inf le_rfl ((inf_le_left.trans (s.loDom p)).trans hs)).trans ?_
    rw [inf_sup_left]
    apply sup_le
    · exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (ih (p + r / 2))
    · exact le_iSup_of_le p (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

private lemma narrow (s : Cut H) {r : ℚ} (hr : 0 < r) :
    s.dom ≤ ⨆ a : ℚ, s.lo a ⊓ s.hi (a + r) := by
  refine onCover s.hasLo fun p => ?_
  refine onCover (inf_le_left.trans s.hasHi) fun q => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((q - p) / (r / 2))
  have hq : q < p + n * (r / 2) := by
    have h := (div_lt_iff₀ (half_pos hr)).mp hn
    linarith
  exact (inf_le_inf inf_le_right (s.up hq)).trans (mesh s hr n p)

private lemma approxOfLower (s : Cut H)
    (hlo : ∀ p, s.lo p ≤ Hits S (fun x => x.lo p)) : Approximated S s := by
  intro d
  refine (inf_le_inf le_rfl (d.roundLo 0)).trans ?_
  rw [inf_iSup₂_eq]
  refine iSup₂_le fun r hr => ?_
  refine (inf_le_inf (narrow s hr) le_rfl).trans ?_
  rw [iSup_inf_eq]
  refine iSup_le fun p => ?_
  refine (inf_le_inf (inf_le_inf (hlo p) le_rfl) le_rfl).trans ?_
  unfold Hits
  rw [iSup_inf_eq, iSup_inf_eq]
  refine iSup_le fun y => le_iSup_of_le y (le_inf ?_ (le_iSup₂_of_le p r ?_))
  · exact inf_le_left.trans (inf_le_left.trans inf_le_left)
  · exact le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right)
      (inf_le_left.trans inf_le_right)

end OMA.S_mo_472243_c2

open OMA.S_mo_472243_c2

theorem OMA.solution : type_of% @OMA.S_mo_472243_c2.main := by
  intro H _ w S hin hb cov
  exact ⟨supCut hin hb cov, rfl, supUpper hin hb cov, approxOfLower _ (fun _ => inf_le_right)⟩
