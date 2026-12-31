import OMAReductions.R_oeis_a132129_R1_H1_R1_H2_R1

-- Credit: @king-p3nguin
-- The reduction author Kumagi already proved the product identity by
-- grouping the nonunit cofactors according to their unique large prime.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/997466b554aee0637d4848ce6c41a5da3d4879ee/reductions/oeis-a132129.R1.H1.R1.H2.R1.lean#L135-L161 (via LTS Wiki)

theorem OMA.solution : OMA.R_oeis_a132129_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a132129_R1_H1_R1_H2_R1.collapse
