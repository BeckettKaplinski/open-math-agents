import OMAReductions.R_oeis_a236025_R1_H3_R1_H1_R1

-- Reduction of oeis-a236025.R1.H3.R1.H1.R1.H1
-- Credit: @qtyan0721 (AI-assisted, OpenAI Codex)
-- Builds on #420602 and the prime ordering from #277402 by @ksepehr.
-- A possible collision is determined by the primes p,P and the gap h = v-u.
-- For a fixed p,h even P is bounded. Two integer maxima recover u and k.
-- For h=1 only P-p < 8p(p+1) matters and u is a single integer quotient.

namespace OMA.R_oeis_a236025_R1_H3_R1_H1_R1_H1_R1

-- Bounds the translated coefficient x = u+r using the smaller input PQ.
set_option maxHeartbeats 4000000 in
theorem smallerBound {P Q k u x : Nat} (hp : 8 ≤ P) (pq : P < Q)
    (hk : 2 ≤ k) (hs : (P+1)*(Q+1)=(k*u^2)^2) (hn : P*Q+1=k*x^2) :
    5*u^2 ≤ 4*x := by
  have h0 := Nat.mul_le_mul hp (show 9 ≤ Q by omega)
  have h1 := Nat.mul_le_mul_left P (show 9 ≤ Q by omega)
  have h2 := Nat.mul_le_mul_right Q hp
  have h3 : 25*((P+1)*(Q+1)) ≤ 32*(P*Q+1) := by
    rw [show (P+1)*(Q+1)=P*Q+P+Q+1 by grind]
    omega
  rw [hs,hn,Nat.mul_pow] at h3
  have hu : 25*u^4 ≤ 16*x^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*k)
    calc
      _ ≤ 25*(k^2*(u^2)^2) := by
        have a := Nat.mul_le_mul_right (25*u^4) (Nat.mul_le_mul_right k hk)
        exact Nat.le_trans a (Nat.le_of_eq (by grind))
      _ ≤ 32*(k*x^2) := h3
      _ = _ := by grind
  by_cases h : 5*u^2 ≤ 4*x
  · exact h
  have c := Nat.pow_lt_pow_left (show 4*x < 5*u^2 by omega) (by decide : 2≠0)
  rw [show (4*x)^2=16*x^2 by grind,show (5*u^2)^2=25*u^4 by grind] at c
  omega

-- Clears both denominators, first without and then with the translation.
set_option maxHeartbeats 4000000 in
theorem comparePair {p q P Q k u v x y : Nat} (hp : 7 ≤ p)
    (hP : p<P) (pq : P<Q) (hk : 2 ≤ k) (hx : 0<x) (hy : x<y)
    (hm : P*Q+1=k*x^2) (hn : p*q+1=k*y^2)
    (hs : (p+1)*(q+1)=(k*v^2)^2) (ht : (P+1)*(Q+1)=(k*u^2)^2) :
    P*(p+1)*u^4 < p*(P+1)*v^4 ∧
    p*(P+1)*v^4*x^2 < P*(p+1)*u^4*y^2 := by
  have hb : P < k*x := by
    by_cases he : k*x ≤ P
    · have b1 := Nat.mul_le_mul he he
      have b2 := Nat.mul_le_mul_left P (Nat.le_of_lt pq)
      have b3 := Nat.mul_le_mul_right (k*x^2) (show 1≤k by omega)
      rw [show k*x*(k*x)=k*(k*x^2) by grind] at b1
      omega
    omega
  have ha : P*(Q+1) < p*(q+1) := by
    have c : k*x^2+k*x ≤ k*y^2 := by
      calc
        _ = k*x*(x+1) := by grind
        _ ≤ k*y*y := Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.le_of_lt hy)) hy
        _ = _ := by grind
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have hb' : p*(q+1)*x^2 < P*(Q+1)*y^2 := by
    have a : (p-1)*x^2 < (P-1)*y^2 := by
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
        (show p-1<P-1 by omega) (Nat.pow_pos hx)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hy) 2))
    rw [show p*(q+1) = k*y^2 + (p-1) by rw [Nat.mul_add];omega,
        show P*(Q+1) = k*x^2 + (P-1) by rw [Nat.mul_add];omega,
        Nat.add_mul,Nat.add_mul,show k*y^2*x^2=k*x^2*y^2 by grind]
    omega
  have b : 0 < (p+1)*(P+1) := Nat.mul_pos (by omega) (by omega)
  have ev : k^2*(p*(P+1)*v^4) = ((p+1)*(P+1))*(p*(q+1)) := by
    calc
      _ = p*(P+1)*(k*v^2)^2 := by grind
      _ = _ := by rw [←hs];grind
  have eu : k^2*(P*(p+1)*u^4) = ((p+1)*(P+1))*(P*(Q+1)) := by
    calc
      _ = P*(p+1)*(k*u^2)^2 := by grind
      _ = _ := by rw [←ht];grind
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=k^2)
    rw [eu,ev]
    exact Nat.mul_lt_mul_of_pos_left ha b
  · apply Nat.lt_of_mul_lt_mul_left (a:=k^2)
    rw [← Nat.mul_assoc,← Nat.mul_assoc (k^2) (P*(p+1)*u^4),ev,eu,Nat.mul_assoc ((p+1)*(P+1)),
      Nat.mul_assoc ((p+1)*(P+1)) (P*(Q+1))]
    exact Nat.mul_lt_mul_of_pos_left hb' b

-- The fourth-root index lies strictly between u and u+3/7.
set_option maxHeartbeats 4000000 in
theorem shiftWindow {A B x y u v : Nat} (a : 0<A) (hu : 0<u) (uv : u<v)
    (cl : 28*(v-u)<u) (hx : 5*u^2 ≤ 4*x) (hy : y+u=x+v)
    (e : A*v^4*x^2 < B*u^4*y^2) :
    A*(7*v+3)^4 < B*(7*u+3)^4 := by
  have bound : 7*(u*v)+3*u < 6*x := by
    have lo := Nat.mul_le_mul_left u (show 29 ≤ u by omega)
    have hi := Nat.mul_le_mul_left u (show 28*v ≤ 29*u by omega)
    rw [show u*(28*v)=28*(u*v) by grind,show u*(29*u)=29*u^2 by grind] at hi
    rw [show u*29=29*u by grind,show u*u=u^2 by grind] at lo
    omega
  have t : u*(7*v+3) < 6*x := by rw [show u*(7*v+3)=7*(u*v)+3*u by grind]; exact bound
  have pos : 0 < u*(7*v+3) := Nat.mul_pos hu (by omega)
  let h := v-u
  have de : v=u+h := by unfold h;omega
  have dy : y=x+h := by omega
  have hp : 0<h := by omega
  have f : (u*(7*v+3))^2*y < (v*(7*u+3))^2*x := by
    have el : v*(7*u+3)=u*(7*v+3)+3*h := by rw [de];grind
    rw [el,dy]
    generalize u*(7*v+3) = w at t pos ⊢
    have t2 : w^2*h < 6*x*w*h := by
      rw [show w^2=w*w by grind]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right t pos) hp
    rw [Nat.mul_add,show (w+3*h)^2*x=w^2*x+6*x*w*h+9*h^2*x by grind]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=u^4*y^2)
  have l := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left f (by decide : 2≠0)) a
  have r := Nat.mul_lt_mul_of_pos_right e (Nat.pow_pos (show 0<7*u+3 by omega) (n:=4))
  calc
    _ = A*((u*(7*v+3))^2*y)^2 := by grind
    _ < A*((v*(7*u+3))^2*x)^2 := l
    _ = A*v^4*x^2*(7*u+3)^4 := by grind
    _ < B*u^4*y^2*(7*u+3)^4 := r
    _ = _ := by grind

-- The upper cut excludes every integer greater than u.
set_option maxHeartbeats 4000000 in
theorem windowUnique {A B h u t : Nat} (ht : 0<t)
    (hu : A*(7*(u+h)+3)^4 < B*(7*u+3)^4)
    (hT : B*t^4 < A*(t+h)^4) : t ≤ u := by
  by_cases e : t ≤ u
  · exact e
  have cmp : (t+h)*(7*u+3) ≤ t*(7*(u+h)+3) := by
    have b := Nat.mul_le_mul_left h (show 7*u+3 ≤ 7*t by omega)
    rw [show (t+h)*(7*u+3) = t*(7*u+3)+h*(7*u+3) by grind,
        show t*(7*(u+h)+3)=t*(7*u+3)+h*(7*t) by grind]
    omega
  have hbad : B*t^4*(7*u+3)^4 < B*t^4*(7*u+3)^4 := by
    calc
      _ < A*(t+h)^4*(7*u+3)^4 := Nat.mul_lt_mul_of_pos_right hT (Nat.pow_pos (by omega))
      _ = A*((t+h)*(7*u+3))^4 := by grind
      _ ≤ A*(t*(7*(u+h)+3))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp 4)
      _ = A*(7*(u+h)+3)^4*t^4 := by grind
      _ < B*(7*u+3)^4*t^4 := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos ht)
      _ = _ := by grind
  omega

set_option maxHeartbeats 4000000 in
theorem indexBound {A B u h : Nat} (ab : A<B)
    (cl : 28*h<u) (cmp : B*u^4 < A*(u+h)^4) :
    (B-A)*u < 8*A*h := by
  have grow : (u+h)^3 ≤ 2*u^3 := by
    have x := Nat.pow_le_pow_left (show 4*(u+h) ≤ 5*u by omega) 3
    rw [show (4*(u+h))^3=64*(u+h)^3 by grind,show (5*u)^3=125*u^3 by grind] at x
    omega
  have d : (u+h)^4 ≤ u^4+8*h*u^3 := by
    have c : (u+h)^4 ≤ u^4+4*h*(u+h)^3 := by
      rw [show u^4+4*h*(u+h)^3=(u+h)^4+6*u^2*h^2+8*u*h^3+3*h^4 by grind]
      omega
    exact Nat.le_trans c (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left (4*h) grow)
      (Nat.le_of_eq (by grind))) _)
  have z := Nat.lt_of_lt_of_le cmp (Nat.mul_le_mul_left A d)
  have L : B*u^4 = A*u^4+(B-A)*u*u^3 := by
    calc
      _ = (A+(B-A))*u^4 := by rw [Nat.add_sub_of_le (Nat.le_of_lt ab)]
      _ = _ := by grind
  rw [L,show A*(u^4+8*h*u^3)=A*u^4+8*A*h*u^3 by grind] at z
  exact Nat.lt_of_mul_lt_mul_right (a:=u^3) (by omega)

set_option maxHeartbeats 4000000 in
theorem squareTest {m n k x h : Nat}
    (hm : m+1=k*x^2) (hn : n+1=k*(x+h)^2) :
    n-m = k*h*(2*x+h) ∧ (n-m-k*h^2)^2=4*k*h^2*(m+1) := by
  have e : n+1=m+1+k*h*(2*x+h) := by rw [hn,hm];grind
  have t : n-m=k*h*(2*x+h) := by omega
  refine ⟨t, ?_⟩
  rw [t,show k*h*(2*x+h)=2*k*h*x+k*h^2 by grind,Nat.add_sub_cancel,hm]
  grind

-- Compare the normalized quartic at k and a larger test value K.
set_option maxHeartbeats 4000000 in
theorem polyLe {k K T U d c H : Nat} (lt : k<K)
    (e : k^2*U + K^2*d = K^2*T + k^2*d)
    (f : k^3*(U^2+K^2*H+2*K*c) ≤ K^3*(T^2+k^2*H+2*k*c)) :
    K*T^2 ≤ 2*(K+k)*d*T+k^3*H+4*k^2*c := by
  let s := K-k
  have sk : K=k+s := by unfold s;omega
  have sp : 0<s := by omega
  have kp : 0<K := by omega
  let D := s*(K+k)*d
  have E : k^2*U+D=K^2*T := by
    have b : K^2*d=k^2*d+D := by unfold D;rw [sk];grind
    omega
  have Q : K^4*T^2 ≤ k^4*U^2+2*K^2*T*D := by
    calc
      _ = (K^2*T)^2 := by grind
      _ ≤ (K^2*T)^2+D^2 := by omega
      _ = _ := by
        rw [show 2*K^2*T*D=2*(K^2*T)*D by grind,← E]
        grind
  let L := K^4*T^2 + k^4*(K^2*H+2*K*c)
  let R := k*K^3*(T^2+k^2*H+2*k*c)+2*K^2*T*D
  have i : L≤R := by
    unfold L R
    have z := Nat.mul_le_mul_left k f
    rw [show k*(k^3*(U^2+K^2*H+2*K*c))=k^4*U^2+k^4*(K^2*H+2*K*c) by grind,
        show k*(K^3*(T^2+k^2*H+2*k*c))=k*K^3*(T^2+k^2*H+2*k*c) by grind] at z
    omega
  have eq : R+s*K*(K^2*T^2)=
      L+s*K*(2*K*(K+k)*d*T+k^3*K*H+2*k^2*(K+k)*c) := by
    unfold R L D
    rw [sk]
    grind
  have z : K^2*T^2 ≤ 2*K*(K+k)*d*T+k^3*K*H+2*k^2*(K+k)*c := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos sp kp)
    omega
  have c1 := Nat.mul_le_mul_left (2*k^2*c) (show K+k ≤ 2*K by omega)
  rw [show 2*k^2*c*(K+k)=2*k^2*(K+k)*c by grind,
      show 2*k^2*c*(2*K)=K*(4*k^2*c) by grind] at c1
  apply Nat.le_of_mul_le_mul_left _ kp
  rw [show K*(K*T^2)=K^2*T^2 by grind,
      show K*(2*(K+k)*d*T+k^3*H+4*k^2*c)=
        2*K*(K+k)*d*T+k^3*K*H+K*(4*k^2*c) by grind]
  omega

set_option maxHeartbeats 4000000 in
theorem scaledX {P k x a b : Nat} (hp : P^2<k*x^2)
    (h : a^2 ≤ b^2*k) (hb : 0<b) : a*P < b*(k*x) := by
  have w : (a*P)^2 < (b*(k*x))^2 := by
    calc
      _ = a^2*P^2 := by grind
      _ ≤ b^2*k*P^2 := Nat.mul_le_mul_right _ h
      _ < b^2*k*(k*x^2) := Nat.mul_lt_mul_of_pos_left hp
        (Nat.mul_pos (Nat.pow_pos hb) (by
          by_cases e : k=0
          · rw [e,Nat.zero_mul] at hp;omega
          omega))
      _ = _ := by grind
  by_cases l : b*(k*x) ≤ a*P
  · have := Nat.pow_le_pow_left l 2
    omega
  omega

-- Reserve 1/25 of the left side for the lower order terms.
set_option maxHeartbeats 4000000 in
theorem leadingCut {k K h x P d T : Nat} (hk : 2 ≤ k) (lt : k<K) (hh : 0<h)
    (hp : P^2<k*x^2) (hd : d≤P) (hT : T=k*h*(2*x+h))
    (spread : 2≤h ∨ 6≤k ∨ (k=2 ∧ 6≤K)) :
    50*(K+k)*d < 24*K*T := by
  have kp : 0<K := by omega
  have q : 7*d < 5*(k*x) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hd)
      (scaledX hp (a:=7) (b:=5) (by omega) (by decide))
  have e : 2*h*(k*x) ≤ T := by
    rw [hT, show k*h*(2*x+h)=2*h*(k*x)+k*h^2 by grind]
    omega
  have r : K+k≤2*K := by omega
  rcases spread with big|big|small
  · have b := Nat.mul_le_mul_right (k*x) (show 4≤2*h by omega)
    have d1 := Nat.mul_le_mul_right (50*d) r
    have d2 := Nat.mul_lt_mul_of_pos_left (show 100*d<24*T by omega) kp
    rw [show 50*(K+k)*d=(K+k)*(50*d) by grind,show 24*K*T=K*(24*T) by grind]
    rw [show 2*K*(50*d)=K*(100*d) by grind] at d1
    exact Nat.lt_of_le_of_lt d1 d2
  · have b := Nat.mul_le_mul_right (k*x) (show 2≤2*h by omega)
    have q2 : 11*d < 5*(k*x) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hd)
        (scaledX hp (a:=11) (b:=5) (by omega) (by decide))
    have d1 := Nat.mul_le_mul_right (50*d) r
    have d2 := Nat.mul_lt_mul_of_pos_left (show 100*d<24*T by omega) kp
    rw [show 50*(K+k)*d=(K+k)*(50*d) by grind,show 24*K*T=K*(24*T) by grind]
    rw [show 2*K*(50*d)=K*(100*d) by grind] at d1
    exact Nat.lt_of_le_of_lt d1 d2
  · have b := Nat.mul_le_mul_right (k*x) (show 2≤2*h by omega)
    have d1 := Nat.mul_le_mul_right (50*d) (show 3*(K+k)≤4*K by omega)
    have d2 := Nat.mul_lt_mul_of_pos_left (show 200*d<72*T by omega) kp
    rw [show 3*(K+k)*(50*d)=3*(50*(K+k)*d) by grind,show 4*K*(50*d)=K*(200*d) by grind] at d1
    rw [show K*(72*T)=3*(24*K*T) by grind] at d2
    omega

set_option maxHeartbeats 4000000 in
theorem remainderCut {k K h x P c T : Nat} (hk : 2 ≤ k) (lt : k<K) (hh : 0<h)
    (hp : P^2<k*x^2) (hc : c≤2*P) (hT : T=k*h*(2*x+h))
    (big : 60*h^2 ≤ x) :
    25*(k^3*h^4+4*k^2*c*h^2) < K*T^2 := by
  have hx : 0<x := by have s := Nat.pow_pos hh (n:=2);omega
  have kn : 0<k := by omega
  have cx : c ≤ 2*k*x := by
    have d := scaledX hp (a:=1) (b:=1) (by omega) (by decide)
    rw [Nat.one_mul,Nat.one_mul] at d
    rw [Nat.mul_assoc];omega
  have sum : 25*h^2+200*x < (2*x+h)^2 := by
    have hi : 1 ≤ h^2 := Nat.pow_pos hh
    have a := Nat.mul_le_mul_right x (show 60≤x by omega)
    have e : 4*x^2 ≤ (2*x+h)^2 :=
      Nat.le_trans (Nat.le_of_eq (show 4*x^2=(2*x)^2 by grind))
        (Nat.pow_le_pow_left (by omega) _)
    rw [show x*x=x^2 by grind] at a
    omega
  calc
    _ = 25*k^3*h^4 + (100*k^2*h^2)*c := by grind
    _ ≤ 25*k^3*h^4 + (100*k^2*h^2)*(2*k*x) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ cx) _
    _ = (k^3*h^2)*(25*h^2+200*x) := by grind
    _ < (k^3*h^2)*(2*x+h)^2 := Nat.mul_lt_mul_of_pos_left sum
      (Nat.mul_pos (Nat.pow_pos kn) (Nat.pow_pos hh))
    _ = k*T^2 := by rw [hT];grind
    _ ≤ K*T^2 := Nat.mul_le_mul_right _ (Nat.le_of_lt lt)

-- The sum and difference of the input identities give the two scalar equations.
set_option maxHeartbeats 4000000 in
theorem encoding {p q P Q k x h u v : Nat}
    (pos : 0<p) (lt : p<P)
    (hm : P*Q+1=k*x^2) (hn : p*q+1=k*(x+h)^2)
    (hs : (p+1)*(q+1)=(k*v^2)^2) (ht : (P+1)*(Q+1)=(k*u^2)^2) :
    let L := (p+1)*(P+1)
    let T := k*h*(2*x+h)
    let d := P-p
    let c := p+P-2
    let a := p*(P+1)*v^4
    let b := P*(p+1)*u^4
    L*T+k^2*b = k^2*a+L*d ∧
    L*(T^2+k^2*h^4+2*k*h^2*c)=k^3*(2*h^2*(a+b)) := by
  dsimp only
  have hv : k^2*(p*(P+1)*v^4)=(p+1)*(P+1)*(k*(x+h)^2+(p-1)) := by
    rw [← hn,show p*q+1+(p-1)=p*(q+1) by rw [Nat.mul_add];omega]
    calc
      _ = p*(P+1)*(k*v^2)^2 := by grind
      _ = _ := by rw [← hs];grind
  have hu : k^2*(P*(p+1)*u^4)=(p+1)*(P+1)*(k*x^2+(P-1)) := by
    rw [← hm,show P*Q+1+(P-1)=P*(Q+1) by rw [Nat.mul_add];omega]
    calc
      _ = P*(p+1)*(k*u^2)^2 := by grind
      _ = _ := by rw [← ht];grind
  constructor
  · rw [hu,hv,show P-1=p-1+(P-p) by omega];grind
  · rw [show k^3*(2*h^2*(p*(P+1)*v^4+P*(p+1)*u^4)) =
        2*k*h^2*(k^2*(p*(P+1)*v^4)+k^2*(P*(p+1)*u^4)) by grind,
        hv,hu,show p+P-2=p-1+(P-1) by omega]
    grind

-- No admissible larger K can lie on or below zero for the quartic.
set_option maxHeartbeats 4000000 in
theorem scaledNoLarger {k K h x P c d T L M G : Nat} (hk : 2 ≤ k) (lt : k<K) (hh : 0<h)
    (hp : P^2<k*x^2) (hd : d≤P) (hc : c≤2*P) (hT : T=k*h*(2*x+h))
    (big : 60*h^2 ≤ x) (spread : 2≤h ∨ 6≤k ∨ (k=2 ∧ 6≤K))
    (lp : 0<L)
    (e : L*T=k^2*M+L*d)
    (f : (k^2*M+L*d)^2+k^2*(L^2*h^4)+2*k*(L^2*h^2*c) = k^3*G)
    (g : (K^2*M+L*d)^2+K^2*(L^2*h^4)+2*K*(L^2*h^2*c) ≤ K^3*G) : False := by
  have E : k^2*(K^2*M+L*d)+K^2*(L*d)= K^2*(L*T)+k^2*(L*d) := by rw [e];grind
  rw [← e] at f
  have F : k^3*((K^2*M+L*d)^2+K^2*(L^2*h^4)+2*K*(L^2*h^2*c)) ≤
       K^3*((L*T)^2+k^2*(L^2*h^4)+2*k*(L^2*h^2*c)) := by
    rw [f,show K^3*(k^3*G)=k^3*(K^3*G) by grind]
    exact Nat.mul_le_mul_left _ g
  have lo := polyLe lt E F
  have hLo : K*T^2 ≤ 2*(K+k)*d*T+k^3*h^4+4*k^2*c*h^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos lp (n:=2))
    rw [show L^2*(K*T^2)=K*(L*T)^2 by grind,
      show L^2*(2*(K+k)*d*T+k^3*h^4+4*k^2*c*h^2)=
        2*(K+k)*(L*d)*(L*T)+k^3*(L^2*h^4)+4*k^2*(L^2*h^2*c) by grind]
    exact lo
  have a := Nat.mul_le_mul_right T (Nat.le_of_lt (leadingCut hk lt hh hp hd hT spread))
  rw [show 50*(K+k)*d*T=25*(2*(K+k)*d*T) by grind,
    show 24*K*T*T=24*(K*T^2) by grind] at a
  have b := remainderCut hk lt hh hp hc hT big
  omega

set_option maxHeartbeats 4000000 in
theorem polyEq {k h c d L T a b : Nat} (hlt : b<a)
    (f : L*T+k^2*b = k^2*a+L*d)
    (g : L*(T^2+k^2*h^4+2*k*h^2*c)=k^3*(2*h^2*(a+b))) :
    L*T=k^2*(a-b)+L*d ∧
    (k^2*(a-b)+L*d)^2+k^2*(L^2*h^4)+2*k*(L^2*h^2*c) = k^3*(2*L*h^2*(a+b)) := by
  have e : L*T=k^2*(a-b)+L*d := by
    have s : k^2*a=k^2*b+k^2*(a-b) := by
      rw [← Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    omega
  refine ⟨e, ?_⟩
  rw [←e]
  calc
    _ = L*(L*(T^2+k^2*h^4+2*k*h^2*c)) := by grind
    _ = _ := by rw [g];grind

set_option maxHeartbeats 4000000 in
theorem requiredDivisor {p q k v x : Nat} (hp : 1 ≤ p)
    (hs : (p+1)*(q+1)=(k*v^2)^2) (hn : p*q+1=k*x^2) :
    k ∣ p^2-1 := by
  have lo : 1 ≤ p^2 := Nat.pow_pos hp
  have e : p*((p+1)*(q+1)) = (p+1)*(p*q+1)+(p^2-1) := by
    have a : p*((p+1)*(q+1))+1=(p+1)*(p*q+1)+p^2 := by grind
    omega
  have l : k ∣ (p+1)*(p*q+1) := by
    rw [hn];exact ⟨(p+1)*x^2,by grind⟩
  apply (Nat.dvd_add_right l).mp
  rw [←e,hs]
  exact ⟨p*k*v^4,by grind⟩

set_option maxHeartbeats 4000000 in
theorem separationData {P Q k u x h : Nat} (hp : 0<P)
    (pq : P<Q) (hu : 28*h<u) (hx : 5*u^2 ≤ 4*x) (hm : P*Q+1=k*x^2) :
    P^2 < k*x^2 ∧ 60*h^2 ≤ x := by
  have a := Nat.mul_lt_mul_of_pos_left pq hp
  have b := Nat.pow_le_pow_left (Nat.le_of_lt hu) 2
  rw [show (28*h)^2=784*h^2 by grind] at b
  rw [show P*P=P^2 by grind] at a
  omega

set_option maxHeartbeats 4000000 in
theorem oddProduct {p q : Nat} (a : p%2=1) (b : q%2=1) : (p*q+1)%2=0 := by
  rw [Nat.add_mod,Nat.mul_mod,a,b]

set_option maxHeartbeats 4000000 in
theorem evenRoot {k z : Nat} (ko : k%2=1) (h : (k*z^2)%2=0) : z%2=0 := by
  rw [Nat.mul_mod,Nat.pow_mod,ko] at h
  by_cases b : z%2=1
  · rw [b] at h;contradiction
  omega

set_option maxHeartbeats 4000000 in
theorem joinScalars {p q P Q k u v r : Nat}
    (lo : 7≤p) (ht : p<P) (pq : P<Q)
    (hk : 2≤k) (u0 : 0<u) (uv : u<v) (hg : 4*p*(v-u)<u)
    (hs : (p+1)*(q+1)=(k*v^2)^2) (hu : (P+1)*(Q+1)=(k*u^2)^2)
    (hm : P*Q+1=k*(u+r)^2) (hn : p*q+1=k*(v+r)^2) :
    let h := v-u
    let A := p*(P+1)
    let B := P*(p+1)
    let a := A*v^4
    let b := B*u^4
    let L := (p+1)*(P+1)
    let d := P-p
    let c := p+P-2
    let M := a-b
    let T := k*h*(2*(u+r)+h)
    b < a ∧ A*(7*v+3)^4 < B*(7*u+3)^4 ∧ d*u < 8*A*h ∧
    k ∣ p^2-1 ∧ k ∣ P^2-1 ∧ P^2 < k*(u+r)^2 ∧ 60*h^2 ≤ (u+r) ∧
    L*T=k^2*M+L*d ∧
    (k^2*M+L*d)^2+k^2*(L^2*h^4)+2*k*(L^2*h^2*c)=k^3*(2*L*h^2*(a+b)) ∧
    P*Q+k*h^2 < p*q ∧ k*h ∣ p*q-P*Q ∧
    (p*q-P*Q-k*h^2)^2=4*k*h^2*(P*Q+1) := by
  dsimp only
  have win := comparePair lo ht pq hk (by omega) (by omega) hm hn hs hu
  have bx := smallerBound (by omega) pq hk hu hm
  have cl : 28*(v-u)<u :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 28≤4*p by omega)) hg
  have ap := Nat.mul_pos (show 0<p by omega) (show 0<P+1 by omega)
  have cut := shiftWindow ap u0 uv cl bx (show v+r+u=u+r+v by omega) win.2
  have ib := indexBound (A:=p*(P+1)) (B:=P*(p+1))
    (by rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm p P];omega) cl
    (by rw [show u+(v-u)=v by omega];exact win.1)
  rw [show P*(p+1)-p*(P+1)=P-p by rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm p P];omega] at ib
  have sd := separationData (by omega) pq cl bx hm
  have hn' := hn
  rw [show v+r=u+r+(v-u) by omega] at hn'
  have enc := encoding (by omega : 0<p) ht hm hn' hs hu
  have pol := polyEq win.1 enc.1 enc.2
  have test := squareTest hm hn'
  have he : p*q-P*Q = 2*k*(v-u)*(u+r)+k*(v-u)^2 := test.1.trans (by grind)
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<2)
    (show 0<k by omega)) (show 0<v-u by omega)) (show 0<u+r by omega)
  exact ⟨win.1,cut,ib,requiredDivisor (by omega) hs hn,requiredDivisor (by omega) hu hm,
    sd.1,sd.2,pol.1,pol.2,by omega,⟨_, test.1⟩,test.2⟩

set_option maxHeartbeats 4000000 in
theorem lastIndex {A B h u d : Nat} (dh : 0<d) (up : 0<u)
    (bound : d*u < 8*A*h)
    (lo : B*u^4 < A*(u+h)^4)
    (hi : A*(7*(u+h)+3)^4 < B*(7*u+3)^4) :
    Nat.findGreatest (fun t => B*t^4 < A*(t+h)^4) (8*A*h/d) = u := by
  have le : u ≤ 8*A*h/d := by
    apply (Nat.le_div_iff_mul_le dh).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt bound
  let F := fun t : Nat => B*t^4 < A*(t+h)^4
  have hl := Nat.le_findGreatest (P:=F) le lo
  have tt := Nat.findGreatest_spec (P:=F) le lo
  exact Nat.le_antisymm (windowUnique (Nat.lt_of_lt_of_le up hl) hi tt) hl

-- A bounded maximum recovers k even if the quartic has another positive root.
set_option maxHeartbeats 4000000 in
theorem lastK {k h x P c d T L M G R : Nat} (hk : 2 ≤ k) (hh : 0<h)
    (hp : P^2<k*x^2) (hd : d≤P) (hc : c≤2*P) (hT : T=k*h*(2*x+h))
    (big : 60*h^2 ≤ x) (choice : 2≤h ∨ k=2 ∨ 6≤k)
    (lp : 0<L) (bp : k≤R)
    (e : L*T=k^2*M+L*d)
    (f : (k^2*M+L*d)^2+k^2*(L^2*h^4)+2*k*(L^2*h^2*c) = k^3*G) :
    Nat.findGreatest (fun z =>
      (2≤h ∨ z=2 ∨ 6≤z) ∧
      (z^2*M+L*d)^2+z^2*(L^2*h^4)+2*z*(L^2*h^2*c) ≤ z^3*G) R = k := by
  let F := fun z : Nat => (2≤h ∨ z=2 ∨ 6≤z) ∧
      (z^2*M+L*d)^2+z^2*(L^2*h^4)+2*z*(L^2*h^2*c) ≤ z^3*G
  have hit : F k := ⟨choice,Nat.le_of_eq f⟩
  have hl := Nat.le_findGreatest (P:=F) bp hit
  have ht := Nat.findGreatest_spec (P:=F) bp hit
  let K := Nat.findGreatest F R
  have hc' : 2≤h ∨ K=2 ∨ 6≤K := ht.1
  by_cases hlt : k<K
  · exact (scaledNoLarger hk hlt hh hp hd hc hT big (by omega) lp e f ht.2).elim
  exact Nat.le_antisymm (Nat.le_of_not_lt hlt) hl

set_option maxHeartbeats 4000000 in
theorem evenObstruction {p P q Q k u v r : Nat}
    (h0 : 7≤p) (a : p<P) (b : P<Q) (c : Q<q)
    (pp : p.Prime) (qq : q.Prime) (PP : P.Prime) (QQ : Q.Prime)
    (hk : 2≤k) (sf : Squarefree k) (uv : u<v)
    (hm : P*Q+1=k*(u+r)^2) (hn : p*q+1=k*(v+r)^2) :
    2≤v-u ∨ k=2 ∨ 6≤k := by
  have ne : k≠4 := by
    intro eq
    have d := Nat.isUnit_iff.mp (sf 2 (by rw [eq];decide))
    omega
  by_cases odd : k%2=1
  · have p1 := pp.eq_two_or_odd
    have q1 := qq.eq_two_or_odd
    have P1 := PP.eq_two_or_odd
    have Q1 := QQ.eq_two_or_odd
    have aa := oddProduct (show p%2=1 by omega) (show q%2=1 by omega)
    have bb := oddProduct (show P%2=1 by omega) (show Q%2=1 by omega)
    rw [hn] at aa
    rw [hm] at bb
    have t := evenRoot odd aa
    have s := evenRoot odd bb
    omega
  omega
-- Two explicit rational bounds on the fourth-root index.
set_option maxHeartbeats 4000000 in
theorem crossCut {A B u v h g : Nat} (up : 0<u) (vp : 0<v)
    (lo : B*u^4 < A*(u+h)^4) (hi : A*(v+g)^4 < B*v^4) :
    u*g < v*h := by
  by_cases ys : u*g < v*h
  · exact ys
  have cmp : (u+h)*v ≤ u*(v+g) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm h v]
    omega
  have bad : B*u^4*v^4 < B*u^4*v^4 := by
    calc
      _ < A*(u+h)^4*v^4 := Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos vp)
      _ = A*((u+h)*v)^4 := by grind
      _ ≤ A*(u*(v+g))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp 4)
      _ = A*(v+g)^4*u^4 := by grind
      _ < B*v^4*u^4 := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos up)
      _ = _ := by grind
  omega

set_option maxHeartbeats 4000000 in
theorem highTrial (A d : Nat) (dp : 0<d) :
    A*((8*A+3*d)+2*d)^4 < (A+d)*(8*A+3*d)^4 := by
  have id : (A+d)*(8*A+3*d)^4 =
      A*((8*A+3*d)+2*d)^4+(d^3*(320*A^2+320*A*d)+81*d^5) := by grind
  rw [id]
  have q := Nat.mul_pos (show 0<81 by decide) (Nat.pow_pos (n:=5) dp)
  omega

set_option maxHeartbeats 4000000 in
theorem lowTrial (w d : Nat) (dp : 0<d) :
    let A := w+d
    let X := 64*w^2+152*w*d+83*d^2
    (A+d)*X^4 < A*(X+16*A*d)^4 := by
  let A := w+d
  let X := 64*w^2+152*w*d+83*d^2
  let Z := 655360*d^4*w^5+3846144*d^5*w^4+8800256*d^6*w^3+
           9815104*d^7*w^2+5349216*d^8*w
  have id : A*(X+16*A*d)^4 = (A+d)*X^4+(Z+1142959*d^9) := by
    unfold A X Z
    grind
  change (A+d)*X^4 < A*(X+16*A*d)^4
  rw [id]
  have q := Nat.mul_pos (show 0<1142959 by decide) (Nat.pow_pos (n:=9) dp)
  omega

set_option maxHeartbeats 4000000 in
theorem twoCuts {A d u h : Nat} (up : 0<u) (dp : 0<d) (da : d≤A)
    (lo : (A+d)*u^4 < A*(u+h)^4) (hi : A*(7*(u+h)+3)^4 < (A+d)*(7*u+3)^4) :
    2*d*u < (8*A+3*d)*h ∧
    56*A*((8*A+3*d)*h) < 56*A*(2*d*u)+48*A*d+35*h*d^2 := by
  have ac := crossCut up (show 0<8*A+3*d by omega) lo (highTrial A d dp)
  rw [Nat.mul_comm u] at ac
  refine ⟨ac,?_⟩
  let w := A-d
  let X := 64*w^2+152*w*d+83*d^2
  have aw : A=w+d := by unfold w; omega
  have bx : (A+d)*X^4 < A*(X+16*A*d)^4 := by rw [aw];exact lowTrial w d dp
  have xx : X+5*d^2 = 8*A*(8*A+3*d) := by
    rw [aw]
    unfold X
    grind
  have dx := Nat.mul_pos (show 0<83 by decide) (Nat.pow_pos (n:=2) dp)
  have pos : 0<X := by unfold X;omega
  rw [show 7*(u+h)+3=7*u+3+7*h by omega] at hi
  have bc := crossCut pos (by omega) bx hi
  calc
    _ = (X+5*d^2)*(7*h) := by rw [xx];grind
    _ = X*(7*h)+35*h*d^2 := by grind
    _ < (7*u+3)*(16*A*d)+35*h*d^2 := Nat.add_lt_add_right bc _
    _ = _ := by grind

set_option maxHeartbeats 4000000 in
theorem narrowBand {A d u h : Nat} (up : 0<u) (dp : 0<d) (da : d≤A)
    (lo : (A+d)*u^4 < A*(u+h)^4) (hi : A*(7*(u+h)+3)^4 < (A+d)*(7*u+3)^4)
    (small : 35*h*d≤8*A) :
    2*d*u < (8*A+3*d)*h ∧ (8*A+3*d)*h < 2*d*u+d := by
  obtain ⟨left,right⟩ := twoCuts up dp da lo hi
  refine ⟨left, Nat.lt_of_mul_lt_mul_left (a:=56*A) ?_⟩
  have z := Nat.mul_le_mul_right d small
  rw [show 35*h*d*d=35*h*d^2 by grind] at z
  rw [show 56*A*(2*d*u+d)=56*A*(2*d*u)+48*A*d+8*A*d by grind]
  omega

set_option maxHeartbeats 4000000 in
theorem gapExclusions {A p P d u h : Nat} (hp : 7≤p) (lt : p<P)
    (eq : A=p*(P+1)) (ed : d=P-p) (up : 0<u)
    (lo : P*(p+1)*u^4 < A*(u+h)^4) (hi : A*(7*(u+h)+3)^4 < P*(p+1)*(7*u+3)^4)
    (small : 35*h*d≤8*A) :
    ¬ d ∣ 8*p*(p+1)*h := by
  have dp : 0<d := by omega
  have ds : P=p+d := by omega
  have ad : P*(p+1)=A+d := by rw [eq,ds];grind
  have da : d≤A := by
    have z := Nat.mul_le_mul_right (P+1) (show 1≤p by omega)
    rw [Nat.one_mul] at z
    omega
  rw [ad] at lo hi
  obtain ⟨a,b⟩ := narrowBand up dp da lo hi small
  rintro ⟨j,hj⟩
  have z : (8*A+3*d)*h = d*(j+(8*p+3)*h) := by
    rw [eq,ds]
    calc
      _ = 8*p*(p+1)*h+d*((8*p+3)*h) := by grind
      _ = _ := by rw [hj,Nat.mul_add]
  rw [z,show 2*d*u=d*(2*u) by grind] at a b
  rw [show d*(2*u)+d=d*(2*u+1) by grind] at b
  have x := Nat.lt_of_mul_lt_mul_left a
  have y := Nat.lt_of_mul_lt_mul_left b
  omega

set_option maxHeartbeats 4000000 in
theorem adjacentGap {p P u : Nat} (hp : 7≤p) (lt : p<P) (up : 0<u)
    (lo : P*(p+1)*u^4 < p*(P+1)*(u+1)^4)
    (hi : p*(P+1)*(7*(u+1)+3)^4 < P*(p+1)*(7*u+3)^4) :
    (¬ (P-p) ∣ 8*p*(p+1)) ∧ P-p < 8*p*(p+1) := by
  let d := P-p
  let A := p*(P+1)
  have dp : 0<d := by unfold d;omega
  have ds : P=p+d := by unfold d;omega
  have ad : P*(p+1)=A+d := by unfold A;rw [ds];grind
  have da : 7*d≤A := Nat.mul_le_mul hp (by omega)
  have small : 35*1*d≤8*A := by omega
  have ex := gapExclusions hp lt (show A=p*(P+1) from rfl) (show d=P-p from rfl) up lo hi small
  rw [Nat.mul_one] at ex
  refine ⟨ex,?_⟩
  rw [ad] at lo hi
  obtain ⟨a,b⟩ := narrowBand up dp (by omega) lo hi small
  have z : (8*A+3*d)*1 = 8*p*(p+1)+d*(2*(4*p+1)+1) := by
    unfold A
    rw [ds]
    grind
  rw [z,show 2*d*u=d*(2*u) by grind] at a b
  by_cases h : 4*p+1<u
  · have l := Nat.mul_le_mul_left d (show 2*(4*p+1)+2≤2*u by omega)
    rw [show d*(2*(4*p+1)+2)=d*(2*(4*p+1)+1)+d by grind] at l
    change d<8*p*(p+1)
    omega
  · have l := Nat.mul_le_mul_left d (show 2*u≤2*(4*p+1) by omega)
    rw [show d*(2*(4*p+1)+1)=d*(2*(4*p+1))+d by grind] at b
    omega

set_option maxHeartbeats 4000000 in
theorem adjacentIndex {p P u : Nat} (hp : 7≤p) (lt : p<P) (up : 0<u)
    (lo : P*(p+1)*u^4 < p*(P+1)*(u+1)^4)
    (hi : p*(P+1)*(7*(u+1)+3)^4 < P*(p+1)*(7*u+3)^4) :
    (8*(p*(P+1))+3*(P-p))/(2*(P-p))=u := by
  let d := P-p
  let A := p*(P+1)
  have dp : 0<d := by unfold d;omega
  have ds : P=p+d := by unfold d;omega
  have ad : P*(p+1)=A+d := by unfold A;rw [ds];grind
  have da : 7*d≤A := Nat.mul_le_mul hp (by omega)
  rw [ad] at lo hi
  obtain ⟨a,b⟩ := narrowBand up dp (by omega) lo hi (by omega)
  rw [Nat.mul_one] at a b
  change (8*A+3*d)/(2*d)=u
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm u];omega
  · rw [show (u+1)*(2*d)=2*d*u+2*d by grind]
    omega

-- For fixed p,h the second prime is bounded even outside the narrow band.
set_option maxHeartbeats 4000000 in
theorem primeCeiling {p P Q k u h : Nat}
    (hp : 7≤p) (lt : p<P) (pq : P<Q) (up : 0<u)
    (lo : P*(p+1)*u^4 < p*(P+1)*(u+h)^4)
    (ht : (P+1)*(Q+1)=(k*u^2)^2) (bk : k≤p^2-1) :
    P < p+8*p*(p+1)+(p^2-1)*((4*p+2)*h)^2 := by
  let d := P-p
  let A := p*(P+1)
  have dp : 0<d := by unfold d;omega
  have ds : P=p+d := by unfold d;omega
  have ad : P*(p+1)=A+d := by unfold A;rw [ds];grind
  rw [ad] at lo
  by_cases sm : d<8*p*(p+1)
  · omega
  have z := crossCut up (show 0<8*A+3*d by omega) lo (highTrial A d dp)
  have rel : 8*A+3*d=8*p*(p+1)+(8*p+3)*d := by unfold A;rw [ds];grind
  have bs : 8*A+3*d ≤ (4*p+2)*(2*d) := by
    rw [rel,show (4*p+2)*(2*d)=d+(8*p+3)*d by grind]
    omega
  have ub : u < (4*p+2)*h := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2*d)
    exact Nat.lt_of_lt_of_le z (Nat.le_trans (Nat.mul_le_mul_right h bs) (Nat.le_of_eq (by grind)))
  have pu : P < k*u^2 := by
    by_cases bad : k*u^2≤P
    · have c := Nat.mul_le_mul (show k*u^2≤P+1 by omega) (show k*u^2≤Q by omega)
      rw [show k*u^2*(k*u^2)=(k*u^2)^2 by grind] at c
      rw [show (P+1)*(Q+1)=(P+1)*Q+(P+1) by grind] at ht
      omega
    omega
  have l := Nat.mul_le_mul bk (Nat.pow_le_pow_left (Nat.le_of_lt ub) 2)
  omega

-- At distance one, k cannot be odd, so the exceptional small squarefree value is 2.
def H1 : Prop :=
  ∀ p P : ℕ, 7≤p → p.Prime → P.Prime → p<P →
    P-p<8*p*(p+1) → (¬ (P-p) ∣ 8*p*(p+1)) →
    let h : ℕ := 1
    let A := p*(P+1)
    let B := P*(p+1)
    let d := P-p
    let u := (8*A+3*d)/(2*d)
    let v := u+h
    let L := (p+1)*(P+1)
    let c := p+P-2
    let M := A*v^4-B*u^4
    let G := 2*L*h^2*(A*v^4+B*u^4)
    let k := Nat.findGreatest (fun z =>
      (2≤h ∨ z=2 ∨ 6≤z) ∧
      (z^2*M+L*d)^2+z^2*(L^2*h^4)+2*z*(L^2*h^2*c) ≤ z^3*G) (p^2-1)
    let q := (k*v^2)^2/(p+1)-1
    let Q := (k*u^2)^2/(P+1)-1
    4*p*h<u → A*(7*v+3)^4 < B*(7*u+3)^4 →
    2≤k → Squarefree k → k ∣ p^2-1 → k ∣ P^2-1 →
    (p+1)*(q+1)=(k*v^2)^2 → (P+1)*(Q+1)=(k*u^2)^2 →
    q.Prime → Q.Prime → P<Q → Q<q → 100000000 < P*Q →
    P*Q+k*h^2 < p*q → k*h ∣ p*q-P*Q →
    (p*q-P*Q-k*h^2)^2=4*k*h^2*(P*Q+1) → False

-- At distance at least two the quartic separation needs no parity condition.
def H2 : Prop :=
  ∀ p P h : ℕ, 7≤p → p.Prime → P.Prime → p<P → 2≤h →
    P < p+8*p*(p+1)+(p^2-1)*((4*p+2)*h)^2 →
    let A := p*(P+1)
    let B := P*(p+1)
    let d := P-p
    let u := Nat.findGreatest (fun t => B*t^4 < A*(t+h)^4) (8*A*h/d)
    let v := u+h
    let L := (p+1)*(P+1)
    let c := p+P-2
    let M := A*v^4-B*u^4
    let G := 2*L*h^2*(A*v^4+B*u^4)
    let k := Nat.findGreatest (fun z =>
      (2≤h ∨ z=2 ∨ 6≤z) ∧
      (z^2*M+L*d)^2+z^2*(L^2*h^4)+2*z*(L^2*h^2*c) ≤ z^3*G) (p^2-1)
    let q := (k*v^2)^2/(p+1)-1
    let Q := (k*u^2)^2/(P+1)-1
    4*p*h<u → A*(7*v+3)^4 < B*(7*u+3)^4 →
    2≤k → Squarefree k → k ∣ p^2-1 → k ∣ P^2-1 →
    (p+1)*(q+1)=(k*v^2)^2 → (P+1)*(Q+1)=(k*u^2)^2 →
    q.Prime → Q.Prime → P<Q → Q<q → 100000000 < P*Q →
    P*Q+k*h^2 < p*q → k*h ∣ p*q-P*Q →
    (p*q-P*Q-k*h^2)^2=4*k*h^2*(P*Q+1) → False

theorem restoreProduct {k v p q c a b s t : Nat}
    (ek : k=c*a*b) (ep : p+1=c*a^2*s) (eq : q+1=c*b^2*t) (st : s*t=v^4) :
    (p+1)*(q+1)=(k*v^2)^2 := by
  rw [ep,eq,ek]
  calc
    _ = (c*a*b)^2 * (s*t) := by grind
    _ = _ := by rw [st]; grind

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a236025_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 k r u v p q P Q c a b s t C A B S T hk sf hu uv _ hm _ hp pp PP QQ qq
    lt1 lt2 lt3 gap _ _ _ k1 e1 e2 st _ _ _ _ _ k2 E1 E2 ST _ _ _ _ m n
  have hs := restoreProduct k1 e1 e2 st
  have ht := restoreProduct k2 E1 E2 ST
  have hits := joinScalars hp lt1 lt2 hk hu uv gap hs ht m n
  obtain ⟨ab,cut,bnd,dp,dP,hx,big,e,f,less,diff,eq⟩ := hits
  have choice := evenObstruction hp lt1 lt2 lt3 pp qq PP QQ hk sf uv m n
  let h := v-u
  have pos : 0<h := by unfold h; omega
  have vv : u+h=v := by unfold h; omega
  have iu := lastIndex (d:=P-p) (h:=h) (A:=p*(P+1)) (B:=P*(p+1))
    (by omega) hu bnd (by rw [vv]; exact ab) (by rw [vv]; exact cut)
  have b0 := Nat.pow_le_pow_left hp 2
  have ik := lastK (k:=k) (h:=h) (x:=u+r) (P:=P) (c:=p+P-2) (d:=P-p)
    (T:=k*h*(2*(u+r)+h)) (L:=(p+1)*(P+1)) (M:=p*(P+1)*v^4-P*(p+1)*u^4)
    (G:=2*((p+1)*(P+1))*h^2*(p*(P+1)*v^4+P*(p+1)*u^4)) (R:=p^2-1)
    hk pos hx (by omega) (by omega) rfl big choice
    (Nat.mul_pos (by omega) (by omega)) (Nat.le_of_dvd (by omega) dp) e f
  have qeq : (k*v^2)^2/(p+1)-1=q := by
    rw [← hs,Nat.mul_div_cancel_left _ (by omega),Nat.add_sub_cancel]
  have Qeq : (k*u^2)^2/(P+1)-1=Q := by
    rw [← ht,Nat.mul_div_cancel_left _ (by omega),Nat.add_sub_cancel]
  have we : P*(p+1)*u^4 < p*(P+1)*(u+h)^4 := by rw [vv];exact ab
  have ce := primeCeiling hp lt1 lt2 hu we ht (Nat.le_of_dvd (by omega) dp)
  have unified : ∀ g : ℕ, g=h →
      let A := p*(P+1)
      let B := P*(p+1)
      let d := P-p
      let u := Nat.findGreatest (fun t => B*t^4 < A*(t+g)^4) (8*A*g/d)
      let v := u+g
      let L := (p+1)*(P+1)
      let c := p+P-2
      let M := A*v^4-B*u^4
      let G := 2*L*g^2*(A*v^4+B*u^4)
      let k := Nat.findGreatest (fun z =>
        (2≤g ∨ z=2 ∨ 6≤z) ∧
        (z^2*M+L*d)^2+z^2*(L^2*g^4)+2*z*(L^2*g^2*c) ≤ z^3*G) (p^2-1)
      let q := (k*v^2)^2/(p+1)-1
      let Q := (k*u^2)^2/(P+1)-1
      4*p*g<u → A*(7*v+3)^4 < B*(7*u+3)^4 →
      2≤k → Squarefree k → k ∣ p^2-1 → k ∣ P^2-1 →
      (p+1)*(q+1)=(k*v^2)^2 → (P+1)*(Q+1)=(k*u^2)^2 →
      q.Prime → Q.Prime → P<Q → Q<q → 100000000 < P*Q →
      P*Q+k*g^2 < p*q → k*g ∣ p*q-P*Q →
      (p*q-P*Q-k*g^2)^2=4*k*g^2*(P*Q+1) → False := by
    intro g eg
    by_cases one : g=1
    · subst g
      have step : h=1 := one
      have w1 := we
      rw [step] at w1
      have high : p*(P+1)*(7*(u+1)+3)^4 < P*(p+1)*(7*u+3)^4 := by
        have v1 := vv
        rw [step] at v1
        rw [v1]; exact cut
      obtain ⟨ex,db⟩ := adjacentGap hp lt1 hu w1 high
      have aj := adjacentIndex hp lt1 hu w1 high
      have adj := h1 p P hp pp PP lt1 db ex
      dsimp only at adj ⊢
      rw [aj] at adj
      rw [iu]
      rw [step]
      exact adj
    · subst g
      exact h2 p P h hp pp PP lt1 (by omega) ce
  have finish := unified h rfl
  dsimp only at finish
  rw [iu,vv,ik,qeq,Qeq] at finish
  exact finish gap cut hk sf dp dP hs ht qq QQ lt2 lt3 hm less diff eq

end OMA.R_oeis_a236025_R1_H3_R1_H1_R1_H1_R1
