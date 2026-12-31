import OMAReductions.R_OeisA228552_conjecture_R2_H2_R1

def omaBL : List (List ℤ) := [[0,4,0,0,0,0,0,-4,0,0,0,0,0,0,0,0],[4,-4,0,0,0,0,-4,4,0,0,0,0,0,0,0,0],[0,0,0,-6,0,-2,0,2,0,4,0,0,0,0,0,4],[0,0,-6,0,-2,0,2,0,4,0,0,0,0,0,4,0],[0,0,0,-2,0,2,0,-2,0,0,0,0,0,4,0,0],[0,0,-2,0,2,0,-2,0,0,0,0,0,4,0,0,0],[0,-4,0,2,0,-2,0,2,0,0,0,4,0,0,0,0],[-4,4,2,0,-2,0,2,-4,0,0,4,0,0,0,0,0],[0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,-4],[0,0,4,0,0,0,0,0,0,0,0,0,0,0,-4,0],[0,0,0,0,0,0,0,4,0,0,0,0,0,-4,0,0],[0,0,0,0,0,0,4,0,0,0,0,0,-4,0,0,0],[0,0,0,0,0,4,0,0,0,0,0,-4,0,0,0,0],[0,0,0,0,4,0,0,0,0,0,-4,0,0,0,0,0],[0,0,0,4,0,0,0,0,0,-4,0,0,0,0,0,0],[0,0,4,0,0,0,0,0,-4,0,0,0,0,0,0,0]]

def omaB : Matrix (Fin 16) (Fin 16) ℤ := fun i j => (omaBL.getD i.val []).getD j.val 0

theorem omaMul : ∀ i j : Fin 16, (OeisA69191.primeMatrix ℤ 16 * omaB) i j = if i = j then 4 else 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA228552_conjecture_R2_H2_R1.H1 := by
  unfold OMA.R_OeisA228552_conjecture_R2_H2_R1.H1
  intro n _ hn
  subst hn
  intro h
  have hm : OeisA69191.primeMatrix ℤ 16 * omaB = (4 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
    ext i j
    rw [omaMul i j, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one] at hd
  unfold OeisA69191.a at h
  rw [h] at hd
  norm_num at hd

