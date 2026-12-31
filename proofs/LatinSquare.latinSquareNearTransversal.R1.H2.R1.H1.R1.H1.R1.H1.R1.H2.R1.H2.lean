import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step LatinSquare.latinSquareNearTransversal.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction LatinSquare.latinSquareNearTransversal.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- VACUOUS: H2 quantifies over n : N with both 300 < n and n <= 300, so the hypotheses contradict.
-- H2 := forall n : Nat, 300 < n -> n <= 300 -> 6 <= n -> Even n -> n % 4 = 0 -> forall (L : LatinSquare n), (not exists f g h : Equiv.Perm (Fin n), forall i j, h (L.mat i j) = f i + g j) -> (not exists (K : Type) (_ : Field K) (f g h : Fin n =~ K), forall i j, h (L.mat i j) = f i + g j) -> exists rho sigma, IsNearTransversal L rho sigma

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n h1 h2
  omega
