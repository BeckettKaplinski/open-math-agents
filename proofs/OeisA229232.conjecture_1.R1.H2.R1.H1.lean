import OMAReductions.R_OeisA229232_conjecture_1_R1_H2_R1

def omaC : List ℕ := [1,74,103,98,79,86,73,116,43,26,109,68,13,80,97,92,49,32,61,104,67,62,37,44,91,72,107,52,59,118,89,82,29,76,47,34,101,112,119,106,95,64,17,94,23,16,83,58,99,110,85,102,77,46,57,96,27,22,65,70,53,88,71,54,41,114,111,38,69,56,117,40,75,100,113,28,51,84,81,108,11,18,15,48,5,36,33,20,105,10,35,66,45,4,87,24,63,60,39,50,7,12,55,120,25,42,121,2,115,14,31,90,21,8,19,6,9,30,93,78,3]

def omaW : List (List ℕ) :=
  (List.range 121).map (fun k => omaC.rotate k) ++ (List.range 121).map (fun k => omaC.reverse.rotate k)

def omaQ : List ℕ := [2,53,73,83,113,151,167,179,197,229,233,239,241,269,347,349,367,433,593,659,719,883,1039,1049,1087,1117,1187,1327,1427,1429,1511,1567,1597,1609,1627,1889,1949,1951,2087,2099,2161,2203,2213,2293,2309,2339,2377,2591,2621,2789,2833,2969,2999,3067,3163,3433,3541,3571,3709,3779,3833,3863,4003,4153,4217,4283,4507,4549,4663,4673,4679,4813,4987,5081,5471,5563,5741,6079,6247,6277,6343,6551,6599,6793,6803,6961,6967,7253,7297,7411,7499,7621,7703,7741,7759,7853,8467,8669,8747,8923,9349,10069,10093,10501,10889,11299,11311,12613,12653,13327]

theorem omaQP : ∀ q ∈ omaQ, q.Prime := by
  simp only [omaQ, List.forall_mem_cons, List.not_mem_nil, imp_true_iff, and_true, IsEmpty.forall_iff]
  norm_num

theorem omaMem : ∀ w ∈ omaW, ∀ pair ∈ w.zip (w.rotate 120), pair.1 * pair.2 - 1 ∈ omaQ := by
  decide +kernel

theorem omaPerm : ∀ w ∈ omaW, w.Perm ((List.range 121).map (· + 1)) := by
  decide +kernel

theorem omaNodup : omaW.Nodup := by
  decide +kernel

theorem omaLen : omaW.length = 242 := by
  decide +kernel

theorem omaLenLe (W L : List (List ℕ)) (hW : W.Nodup) (h : ∀ w ∈ W, w ∈ L) : W.length ≤ L.length := by
  rw [← List.toFinset_card_of_nodup hW]
  exact le_trans (Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx)))) (List.toFinset_card_le L)

theorem OMA.solution : OMA.R_OeisA229232_conjecture_1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA229232_conjecture_1_R1_H2_R1.H1
  intro n _ _ hn
  subst hn
  unfold OeisA229232.a
  simp only [show ¬ (121 < 3) by norm_num, if_false]
  apply Nat.div_pos _ (by norm_num)
  refine le_trans (show 2 * 121 ≤ omaW.length by rw [omaLen]) (omaLenLe _ _ omaNodup ?_)
  intro w hw
  rw [List.mem_filter, List.mem_permutations']
  refine ⟨omaPerm w hw, ?_⟩
  rw [List.all_eq_true]
  intro pair hp
  exact decide_eq_true (omaQP _ (omaMem w hw pair hp))
