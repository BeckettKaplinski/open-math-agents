import OMAStatements.S_mo_83982_c2
open OMA.S_mo_83982_c2
namespace Reduction


def R (b : Prop) (v u : V3) : Prop :=
  ∃ g : V3 ≃ V3, (∀ a c, g (a+c) = g a + g c) ∧
    (∀ a, g (r3 a) = r3 (g a)) ∧ (∀ a, q3 (g a) = q3 a) ∧
    (b → ∀ a, (g a).2.2.2 = 0 ↔ a.2.2.2 = 0) ∧ g v = u

variable {b : Prop} {v u y : V3}

lemma refl (b : Prop) (v : V3) : R b v v :=
  ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, rfl⟩

lemma R.trans (h : R b v u) (k : R b u y) : R b v y := by
  obtain ⟨f,a,c,d,e,rfl⟩ := h
  obtain ⟨g,i,l,m,n,rfl⟩ := k
  exact ⟨f.trans g, fun x z => by simp [a,i], fun x => by simp [c,l],
    fun x => by simp [d,m], fun hb x => (n hb _).trans (e hb _), rfl⟩

lemma make (b : Prop) (f g : V3 → V3)
    (l : ∀ a, g (f a) = a) (r : ∀ a, f (g a) = a)
    (a : ∀ p q, f (p+q) = f p + f q)
    (c : ∀ p, f (r3 p) = r3 (f p)) (d : ∀ p, q3 (f p) = q3 p)
    (e : b → ∀ p, (f p).2.2.2 = 0 ↔ p.2.2.2 = 0)
    (h : f v = u) : R b v u :=
  ⟨⟨f,g,l,r⟩,a,c,d,e,h⟩

def j (d : E) := rho d + rho d - d

variable {t x z w : E}

lemma turn : R b (t,x,z,w) (t,rho x,z,w) := by
  apply make b (fun (t,x,z,w) => (t,rho x,z,w)) (fun (t,x,z,w) => (t,x-rho x,z,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

lemma back : R b (t,x,z,w) (t,x-rho x,z,w) := by
  apply make b (fun (t,x,z,w) => (t,x-rho x,z,w)) (fun (t,x,z,w) => (t,rho x,z,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

lemma spin : R b (t,x,z,w) (t,x,rho z,w) := by
  apply make b (fun (t,x,z,w) => (t,x,rho z,w)) (fun (t,x,z,w) => (t,x,z-rho z,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

lemma unitT : R b (t,x,z,w) (rho t,x,z,w) := by
  apply make b (fun (t,x,z,w) => (rho t,x,z,w)) (fun (t,x,z,w) => (t-rho t,x,z,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

lemma swap : R b (t,x,z,w) (t,z,x,w) := by
  apply make b (fun (t,x,z,w) => (t,z,x,w)) (fun (t,x,z,w) => (t,z,x,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

lemma swapW (hb : ¬ b) : R b (t,x,z,w) (t,x,w,z) := by
  apply make b (fun (t,x,z,w) => (t,x,w,z)) (fun (t,x,z,w) => (t,x,w,z))
  case e => exact fun h => (hb h).elim
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

set_option maxHeartbeats 1000000 in
lemma shift : R b (t,x,z,w) (t+z+rho (t-x),x+z+rho (t-x),z+(t-x),w) := by
  apply make b (fun (t,x,z,w) => (t+z+rho (t-x),x+z+rho (t-x),z+(t-x),w)) (fun (t,x,z,w) => (t-z+((t-x)-rho (t-x)),x-z+((t-x)-rho (t-x)),z-(t-x),w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

set_option maxHeartbeats 1000000 in
lemma plus : R b (t,x,z,w) (t+j (t-x),x+j (t-x),z,w) := by
  apply make b (fun (t,x,z,w) => (t+j (t-x),x+j (t-x),z,w)) (fun (t,x,z,w) => (t-j (t-x),x-j (t-x),z,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

set_option maxHeartbeats 1000000 in
lemma minus : R b (t,x,z,w) (t-j (t-x),x-j (t-x),z,w) := by
  apply make b (fun (t,x,z,w) => (t-j (t-x),x-j (t-x),z,w)) (fun (t,x,z,w) => (t+j (t-x),x+j (t-x),z,w))
  case e => intros; rfl
  case h => rfl
  all_goals
    intros
    simp [q3,r3,N,j,rho,Prod.ext_iff] <;> (repeat' apply And.intro) <;> ring

lemma nn (a : E) : 0 ≤ N a := by
  unfold N
  nlinarith [sq_nonneg (a.1+a.2)]

lemma zeroN {a : E} (h : N a = 0) : a = 0 := by
  unfold N at h
  have h1 : a.1 ^ 2 + a.2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (a.1+a.2)]
  ext <;> simp <;> nlinarith

lemma Nr (a : E) : N (rho a) = N a := by simp [N,rho]; ring

def D (a : V3) := N (a.1-a.2.1)
def S (a : V3) := N a.2.2.1 + N a.2.2.2
def T (a : V3) := N a.1

structure Best (b : Prop) (a : V3) : Prop where
  fst : ∀ {u}, R b a u → D a ≤ D u
  snd : ∀ {u}, R b a u → D u = D a → S a ≤ S u
  thd : ∀ {u}, R b a u → D u = D a → S u = S a → T a ≤ T u

lemma least (P : V3 → Prop) (f : V3 → ℤ) (h : ∃ a, P a) (n : ∀ a, 0 ≤ f a) :
    ∃ a, P a ∧ ∀ u, P u → f a ≤ f u := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨_,⟨a,ha,rfl⟩,m⟩ := Int.exists_least_of_bdd
    (P := fun k => ∃ a, P a ∧ f a = k)
    ⟨0,by rintro _ ⟨u,_,rfl⟩; exact n u⟩ ⟨_,v,hv,rfl⟩
  exact ⟨a,ha,fun u hu => m _ ⟨u,hu,rfl⟩⟩

lemma best (b : Prop) (v : V3) : ∃ a, R b v a ∧ Best b a := by
  obtain ⟨p,hp,mp⟩ := least (R b v) D ⟨v,refl b v⟩ (fun _ => nn _)
  obtain ⟨q,⟨hq,dq⟩,mq⟩ := least (fun a => R b v a ∧ D a = D p) S
    ⟨p,hp,rfl⟩ (fun _ => add_nonneg (nn _) (nn _))
  obtain ⟨a,⟨ha,da,sa⟩,ma⟩ := least (fun a => R b v a ∧ D a = D p ∧ S a = S q) T
    ⟨q,hq,dq,rfl⟩ (fun _ => nn _)
  exact ⟨a,ha,fun h => da.le.trans (mp _ (ha.trans h)),
    fun h d => sa.le.trans (mq _ ⟨ha.trans h,d.trans da⟩),
    fun h d s => ma _ ⟨ha.trans h,d.trans da,s.trans sa⟩⟩

lemma Best.move (m : Best b v) (h : R b v u) (d : D u = D v)
    (s : S u = S v) (e : T u = T v) : Best b u :=
  ⟨fun k => d.le.trans (m.fst (h.trans k)),
   fun k l => s.le.trans (m.snd (h.trans k) (l.trans d)),
   fun k l i => e.le.trans (m.thd (h.trans k) (l.trans d) (i.trans s))⟩

lemma Best.spinZ (m : Best b (t,x,z,w)) : Best b (t,x,rho z,w) :=
  m.move spin rfl (by simp [S,Nr]) rfl

lemma Best.exchange (m : Best b (t,x,z,w)) (h : ¬ b) : Best b (t,x,w,z) :=
  m.move (swapW h) rfl (by simp [S,add_comm]) rfl

lemma Best.short (m : Best b (t,x,z,w)) : N z ≤ N (z+(t-x)) := by
  have h := m.snd shift (by simp [D,add_sub_add_right_eq_sub])
  exact le_of_add_le_add_right h

-- 六个单位方向给出的六边形界。
set_option maxHeartbeats 1000000 in
lemma hex (p q B : ℤ) (a : -B ≤ p) (c : p ≤ B) (e : -B ≤ q) (f : q ≤ B)
    (g : -B ≤ p-q) (h : p-q ≤ B) : p^2-p*q+q^2 ≤ B^2 := by
  have hp : p^2 ≤ B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr c) (show 0 ≤ B+p by omega)]
  have hq : q^2 ≤ B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr f) (show 0 ≤ B+q by omega)]
  have hd : (p-q)^2 ≤ B^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B+(p-q) by omega)]
  rcases le_total p q with k|k
  · rcases le_total 0 p with i|i
    · nlinarith [mul_nonneg i (sub_nonneg.mpr k)]
    rcases le_total 0 q with l|l
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg i l]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.mpr k)]
  · rcases le_total 0 q with i|i
    · nlinarith [mul_nonneg i (sub_nonneg.mpr k)]
    rcases le_total 0 p with l|l
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg i l]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.mpr k)]

def tr (a d : E) := N (a+d) - N a - N d

set_option maxHeartbeats 1000000 in
lemma Best.bound (m : Best b (t,x,z,w)) (d : E) (B : ℤ)
    (h : ∀ y, Best b (t,x,y,w) → N y = N z → -B ≤ tr y d) :
    3 * N z * N d ≤ B^2 := by
  have a := h _ m rfl
  have c := h _ m.spinZ (Nr _)
  have e := h _ m.spinZ.spinZ (by simp only [Nr])
  have f := h _ m.spinZ.spinZ.spinZ (by simp only [Nr])
  have g := h _ m.spinZ.spinZ.spinZ.spinZ (by simp only [Nr])
  have i := h _ m.spinZ.spinZ.spinZ.spinZ.spinZ (by simp only [Nr])
  have k : 3 * N z * N d = (tr z d)^2 - tr z d * tr (rho z) d + (tr (rho z) d)^2 := by
    simp [tr,N,rho]; ring
  rw [k]
  apply hex _ _ _ a _ c <;> simp [tr,N,rho] at * <;> linarith only [e,f,g,i]

lemma Best.small (m : Best b (t,x,z,w)) (hd : 0 < N (t-x)) :
    3 * N z ≤ N (t-x) := by
  have k := m.bound (t-x) (N (t-x)) (by
    intro y my _
    unfold tr
    linarith only [my.short])
  rw [sq] at k
  exact le_of_mul_le_mul_right k hd

lemma Best.vanish (m : Best b (t,0,z,w)) (ht : 0 < N t) : z = 0 := by
  have k := m.bound (-t) (N z) (by
    intro y my hy
    have l : N (t-0) ≤ N (t-y) := my.fst swap
    have e : N (y + -t) = N (t-y) := by simp [N]; ring
    have f : N (-t) = N t := by simp [N]
    simp only [sub_zero] at l
    unfold tr
    linarith only [l,e,f,hy])
  rw [show N (-t) = N t by simp [N]] at k
  have s := m.small (by simpa using ht)
  rw [sub_zero] at s
  apply zeroN
  by_contra h
  have p := lt_of_le_of_ne (nn z) (Ne.symm h)
  nlinarith [mul_le_mul_of_nonneg_left s p.le]

-- 在最小代表元处，两个旋转和两个纯虚平移迫使 t = t-x。
set_option maxHeartbeats 1000000 in
lemma squeeze (L A C H : ℤ) (hl : 0 < L) (ha : 0 < A) (hu : A ≤ 2*L)
    (eq : 4*L*H = A^2 + 3*C^2)
    (p : A+3*C ≤ 2*H) (q : A-3*C ≤ 2*H)
    (r : -L ≤ C) (s : C ≤ L) : H+L-A = 0 := by
  have u := mul_nonneg ha.le (sub_nonneg.mpr hu)
  have c0 : C = 0 := by
    rcases lt_trichotomy C 0 with k|k|k
    · nlinarith only [eq,u,mul_le_mul_of_nonneg_left q hl.le,
        mul_neg_of_neg_of_pos k (show 0 < 2*L+C by omega)]
    · exact k
    · nlinarith only [eq,u,mul_le_mul_of_nonneg_left p hl.le,
        mul_pos k (show 0 < 2*L-C by omega)]
  subst C
  have a : A = 2*L := by
    by_contra h
    nlinarith only [eq,mul_le_mul_of_nonneg_left p hl.le,
      mul_pos ha (show 0 < 2*L-A by omega)]
  subst A
  apply mul_left_cancel₀ hl.ne'
  nlinarith only [eq]

def cross (a d : E) := a.2*d.1-a.1*d.2

set_option maxHeartbeats 1000000 in
lemma Best.center (m : Best b (t,x,z,w)) (h : q3 (t,x,z,w) = -1)
    (hw : b → w = 0) : x = 0 := by
  simp only [q3] at h
  have hd : 0 < N (t-x) := by
    have k := nn (t-x)
    by_contra! l
    have e := sub_eq_zero.mp (zeroN (le_antisymm l k))
    rw [e] at h
    linarith [nn z, nn w]
  have hz := m.small hd
  have hw' : 3*N w ≤ N (t-x) := by
    by_cases hb : b
    · rw [hw hb, show N 0 = 0 by rfl]
      omega
    · exact (m.exchange hb).small hd
  have a : tr t (t-x) = N t + N (t-x) - N x := by simp [tr,N]; ring
  have p : N (t-x) ≤ N (t-rho x) := m.fst turn
  have q : N (t-x) ≤ N (t-(x-rho x)) := m.fst back
  have r : N t ≤ N (t+j (t-x)) := m.thd plus (by simp [D]) rfl
  have s : N t ≤ N (t-j (t-x)) := m.thd minus (by simp [D]) rfl
  have k : N t + N (t-x) - tr t (t-x) = 0 := by
    apply squeeze _ _ (cross t (t-x)) _ hd
    · have := nn z
      have := nn w
      omega
    · omega
    · simp [tr,cross,N]; ring
    all_goals
      simp [tr,cross,N,j,rho] at p q r s ⊢
      linarith only [p,q,r,s]
  exact zeroN (by omega)

set_option maxHeartbeats 1000000 in
lemma normalize (h : N t = 1) (b : Prop) : R b (t,0,0,0) ((1,0),0,0,0) := by
  obtain ⟨a,c⟩ := t
  change a^2+a*c+c^2 = 1 at h
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg (a+2*c)]
  have hc : c^2 ≤ 1 := by nlinarith [sq_nonneg (2*a+c)]
  have la : -1 ≤ a := by nlinarith
  have ua : a ≤ 1 := by nlinarith
  have lc : -1 ≤ c := by nlinarith
  have uc : c ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases c <;> norm_num at h
  all_goals
    first
    | exact refl _ _
    | exact unitT
    | exact unitT.trans unitT
    | exact unitT.trans (unitT.trans unitT)
    | exact unitT.trans (unitT.trans (unitT.trans unitT))
    | exact unitT.trans (unitT.trans (unitT.trans (unitT.trans unitT)))

lemma reduce (b : Prop) (h : q3 v = -1) (hv : b → v.2.2.2 = 0) :
    R b v ((1,0),0,0,0) := by
  obtain ⟨⟨t,x,z,w⟩,k,m⟩ := best b v
  have aux : q3 (t,x,z,w) = -1 ∧ (b → w = 0) := by
    obtain ⟨g,_,_,f,l,e⟩ := k
    change q3 (t,x,z,w) = -1 ∧ (b → (t,x,z,w).2.2.2 = 0)
    rw [← e,f,h]
    exact ⟨rfl,fun hb => (l hb v).mpr (hv hb)⟩
  obtain ⟨eq,hw⟩ := aux
  have ex := m.center eq hw
  subst x
  simp only [q3,show N 0 = 0 by rfl] at eq
  have ht : 0 < N t := by linarith [nn z,nn w]
  have ez := m.vanish ht
  have ew : w = 0 := by
    by_cases hb : b
    · exact hw hb
    · exact (m.exchange hb).vanish ht
  subst z w
  rw [show N 0 = 0 by rfl] at eq
  exact k.trans (normalize (by omega) b)

def incl (v : V2) : V3 := (v.1,v.2.1,v.2.2,0)
def proj (a : V3) : V2 := (a.1,a.2.1,a.2.2.1)

lemma ip (a : V3) (h : a.2.2.2 = 0) : incl (proj a) = a := by
  simp [incl,proj,h.symm]

lemma qi (v : V2) : q3 (incl v) = q2 v := by
  simp [incl,q3,q2,show N 0 = 0 by rfl]

lemma two : OneOrbit r2 q2 ((1,0),0,0) := by
  refine ⟨by rfl, ?_⟩
  intro v h
  obtain ⟨g,ga,gr,gq,gw,ge⟩ := reduce (v := incl v) True ((qi v).trans h) (fun _ => rfl)
  have l (a : V2) : incl (proj (g (incl a))) = g (incl a) :=
    ip _ ((gw trivial _).mpr rfl)
  have r (a : V2) : incl (proj (g.symm (incl a))) = g.symm (incl a) := by
    apply ip
    apply (gw trivial _).mp
    rw [g.apply_symm_apply]
    rfl
  let f : V2 ≃ V2 :=
    { toFun := fun a => proj (g (incl a))
      invFun := fun a => proj (g.symm (incl a))
      left_inv := by intro a; dsimp; rw [l,g.symm_apply_apply]; rfl
      right_inv := by intro a; dsimp; rw [r,g.apply_symm_apply]; rfl }
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a c
    have e : incl (a+c) = incl a + incl c := by simp [incl]
    change proj (g (incl (a+c))) = _
    rw [e,ga]
    rfl
  · intro a
    have e : incl (r2 a) = r3 (incl a) := by rfl
    change proj (g (incl (r2 a))) = _
    rw [e,gr]
    rfl
  · intro a
    change q2 (proj (g (incl a))) = _
    rw [← qi,l,gq,qi]
  · exact congrArg proj ge

lemma three : OneOrbit r3 q3 ((1,0),0,0,0) := by
  refine ⟨by rfl, ?_⟩
  intro v h
  obtain ⟨g,a,c,d,_,e⟩ := reduce False h False.elim
  exact ⟨g,a,c,d,e⟩

end Reduction

theorem OMA.solution : type_of% @OMA.S_mo_83982_c2.main :=
  ⟨Reduction.two, Reduction.three⟩
