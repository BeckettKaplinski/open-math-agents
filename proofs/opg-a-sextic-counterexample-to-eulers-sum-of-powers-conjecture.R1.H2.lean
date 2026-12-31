import OMAReductions.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1
import Mathlib

-- Step opg-a-sextic-counterexample-to-eulers-sum-of-powers-conjecture.R1.H2.
-- Writing s = d + 2k, the two constraints give v = d * k + k ^ 2 and
-- u = d ^ 2 + 2 * v, so x = d + k and y = k satisfy x ^ 2 + y ^ 2 = u and x * y = v.
-- The reduction already carries this argument as `reconstruct`.
-- Credit: @benfavre

theorem OMA.solution :
    OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1.H2 :=
  OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1.reconstruct
