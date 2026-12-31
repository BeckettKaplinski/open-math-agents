import OMAStatements.S_oeis_a290821_c2

open OMA.S_oeis_a290821_c2
namespace Tri290821

def rot (t : Tile) : Tile := (t.2.1,t.2.2,t.1)

lemma rotSide (t : Tile) : side (rot t) = side t := by
  simp only [rot, side]
  congr 1
  omega

lemma flat (x y z : ℝ) (h : x+y+z=0) (i j k : Bool) (hm : ¬ (i=j ∧ j=k))
    (a b c : ℤ) (hs : a+b+c=0) : sector x y z i j k (a,b,c) = 0 := by
  have e : (a : ℝ) + b + c = 0 := by exact_mod_cast hs
  unfold sector
  split
  · rename_i bad
    simp only [above] at bad
    rcases bad with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · rcases ha with ha | ⟨ha, rfl⟩ <;> rcases hb with hb | ⟨hb, rfl⟩ <;>
        rcases hc with hc | ⟨hc, rfl⟩ <;> first | exact (hm ⟨rfl,rfl⟩).elim | linarith
    · have ha' : x ≤ a := le_of_not_gt fun hh => ha (.inl hh)
      have hb' : y ≤ b := le_of_not_gt fun hh => hb (.inl hh)
      have hc' : z ≤ c := le_of_not_gt fun hh => hc (.inl hh)
      have hi : i ≠ true := fun hh => ha (.inr ⟨by linarith,hh⟩)
      have hj : j ≠ true := fun hh => hb (.inr ⟨by linarith,hh⟩)
      have hk : k ≠ true := fun hh => hc (.inr ⟨by linarith,hh⟩)
      cases i <;> cases j <;> cases k <;> simp_all
  · rfl

abbrev PairFn := ℤ → ℤ → ℤ

def Good (F : Tile → ℤ) : Prop :=
  (∀ a b c : ℤ, a+b+c=0 → F (a,b,c) = 0) ∧
  ∃ P Q R : PairFn, ∀ a b c, F (a,b,c) = P a b + Q b c + R c a

lemma rotateGood {F : Tile → ℤ} (h : Good F) : Good (F ∘ rot) := by
  obtain ⟨h,P,Q,R,e⟩ := h
  refine ⟨fun a b c ha => h b c a (by omega), R,P,Q, ?_⟩
  intro a b c
  change F (b,c,a) = _
  rw [e]
  abel

open Classical in
noncomputable def bit (x : ℝ) (i : Bool) (a : ℤ) : ℤ :=
  if above x i a then 1 else 0

lemma sectorGood (x y z : ℝ) (h : x+y+z=0) (i j k : Bool) (hm : ¬ (i=j ∧ j=k)) :
    Good (sector x y z i j k) := by
  refine ⟨flat x y z h i j k hm,
    fun a b => 1 - bit x i a + bit x i a * bit y j b,
    fun b c => -bit y j b + bit y j b * bit z k c,
    fun c a => -bit z k c + bit z k c * bit x i a, ?_⟩
  intro a b c
  by_cases ha : above x i a <;> by_cases hb : above y j b <;>
    by_cases hc : above z k c <;> norm_num [sector, bit, ha, hb, hc]

def xy (t : Tile) := (t.1,t.2.1)
def yz (t : Tile) := (t.2.1,t.2.2)
def zx (t : Tile) := (t.2.2,t.1)

lemma sums (F : Tile → ℤ) (P Q R : PairFn)
    (e : ∀ a b c, F (a,b,c) = P a b + Q b c + R c a) (L : List Tile) :
    (L.map F).sum = ((L.map xy).map (Function.uncurry P)).sum +
      ((L.map yz).map (Function.uncurry Q)).sum +
      ((L.map zx).map (Function.uncurry R)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rcases t with ⟨a,b,c⟩
    simp only [List.map_cons, List.sum_cons, ih, e, xy, yz, zx, Function.uncurry]
    abel

def core : List Tile :=
  [(39,-82,0), (39,-39,39), (39,-78,43), (35,-78,50), (35,-85,43),
   (42,-85,40), (42,-82,43), (82,-82,40), (0,-122,67), (0,-67,39),
   (28,-67,67), (28,-95,50), (28,-78,39), (45,-85,50), (45,-95,40),
   (55,-95,67), (55,-122,40)]

def seed : List Tile := (82,-122,0) :: (0,-39,0) :: core

def zeros : List Tile :=
  [(39,-82,43), (39,-39,0), (39,-78,39), (35,-78,43), (35,-85,50),
   (42,-85,43), (42,-82,40), (82,-122,40), (82,-82,0), (0,-67,67),
   (0,-39,39), (28,-67,39), (28,-95,67), (28,-78,50), (45,-95,50),
   (45,-85,40), (55,-95,40), (55,-122,67)]

def refList : List Tile := (0,-122,0) :: zeros

set_option maxHeartbeats 1000000 in
lemma initCert (F : Tile → ℤ) (h : Good F) : (seed.map F).sum = F (0,-122,0) := by
  obtain ⟨h,P,Q,R,e⟩ := h
  have hx : (seed.map xy).Perm (refList.map xy) := by decide
  have hy : (seed.map yz).Perm (refList.map yz) := by decide
  have hz : (seed.map zx).Perm (refList.map zx) := by decide
  have he : (seed.map F).sum = (refList.map F).sum := by
    rw [sums F P Q R e, sums F P Q R e refList,
        (hx.map (Function.uncurry P)).sum_eq, (hy.map (Function.uncurry Q)).sum_eq,
        (hz.map (Function.uncurry R)).sum_eq]
  have hz' : ∀ t ∈ zeros, t.1 + t.2.1 + t.2.2 = 0 := by decide
  have dz : (zeros.map F).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx'
    exact h _ _ _ (hz' t ht)
  rw [he, refList, List.map_cons, List.sum_cons, dz, add_zero]

def State (u v s : ℕ) (n : ℕ) : Prop :=
  u < v ∧ v < s ∧ s < u + v ∧
  ∃ (a b c A B : ℤ) (L : List Tile),
    ((a+b+c = -(s : ℤ) ∧ A-a = u ∧ B-b = v) ∨
     (a+b+c = (s : ℤ) ∧ a-A = u ∧ b-B = v)) ∧
    L.length + 2 = n ∧ (∀ t ∈ L, 0 < side t) ∧
    (L.map side).foldr Nat.gcd 0 = 1 ∧
    ∀ F, Good F → F (A,b,c) + (F (a,B,c) + (L.map F).sum) = F (a,b,c)

lemma initial : State 82 83 122 19 := by
  refine ⟨by decide, by decide, by decide, 0,-122,0,82,-39,core,
    by decide, by decide, by decide, by decide, ?_⟩
  intro F h
  simpa only [seed, List.map_cons, List.sum_cons] using initCert F h

lemma gcdRot (L : List Tile) :
    ((L.map rot).map side).foldr Nat.gcd 0 = (L.map side).foldr Nat.gcd 0 := by
  simp [List.map_map, Function.comp_def, rotSide]

-- 三个坐标中每次只取两个，故长方体八顶点的交错和为零。
lemma cube (F : Tile → ℤ) (hf : Good F) (a b c A B C : ℤ)
    (hc : a+b+C=0) (m : ℤ)
    (hm : F (A,b,c) + (F (a,B,c) + m) = F (a,b,c)) :
    F (A,b,C) + (F (A,B,c) + (F (a,B,C) + m)) = F (A,B,C) := by
  obtain ⟨h,P,Q,R,e⟩ := hf
  have hz := h a b C hc
  simp only [e] at hz hm ⊢
  linarith only [hz,hm]

lemma step {u v s n : ℕ} (st : State u v s n) : State v s (u+v) (n+1) := by
  obtain ⟨hu,hv,hs,a,b,c,A,B,L,he,hl,hp,hg,ht⟩ := st
  let C := -a-b
  refine ⟨hv,hs,by omega,B,C,A,b,c,(B,C,a) :: L.map rot, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [C]
    omega
  · simp only [List.length_cons,List.length_map]
    omega
  · intro t h
    rcases List.mem_cons.mp h with rfl | h
    · simp only [side,C]
      omega
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      rw [rotSide]
      exact hp w hw
  · rw [List.map_cons, List.foldr_cons, gcdRot, hg, Nat.gcd_one_right]
  · intro F hf
    rw [List.map_cons,List.sum_cons,List.map_map]
    exact cube (F ∘ rot) (rotateGood hf) a b c A B C (by dsimp [C]; omega)
      _ (ht _ (rotateGood hf))

lemma finish {u v s n : ℕ} (st : State u v s n) : HasPrimitiveDissection n s := by
  obtain ⟨hu,hv,hs,a,b,c,A,B,L,he,hl,hp,hg,ht⟩ := st
  refine ⟨(a,b,c),(A,b,c) :: (a,B,c) :: L, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [side]
    omega
  · simp only [List.length_cons]
    omega
  · intro t h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · simp only [side]
      omega
    · simp only [side]
      omega
    · exact hp t h
  · simp only [List.map_cons,List.foldr_cons,hg,Nat.gcd_one_right]
  · intro x y z h i j k hm
    simp only [List.map_cons,List.sum_cons]
    exact ht _ (sectorGood x y z h i j k hm)

lemma grow (k : ℕ) (hk : 21 ≤ k) :
    ∃ u v s, State u v s k ∧ padovan (k+2) < u ∧
      padovan (k+3) < v ∧ padovan (k+4) < s := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨122,165,205,step (step initial), ?_⟩
    decide
  | succ k _ ih =>
    obtain ⟨u,v,s,st,hu,hv,hs⟩ := ih
    refine ⟨v,s,u+v,step st,hv,hs,?_⟩
    change padovan ((k+2)+3) < u+v
    rw [padovan]
    rw [Nat.add_comm u v]
    exact Nat.add_lt_add hv hu

end Tri290821

theorem OMA.solution : type_of% @OMA.S_oeis_a290821_c2.main := by
  intro k hk
  obtain ⟨u,v,s,st,_,_,hs⟩ := Tri290821.grow k hk
  exact ⟨s,hs,Tri290821.finish st⟩
