import OMAReductions.R_oeis_a284026_R3_H1_R1_H1_R1

-- Credit: @qtyan0721. AI-assisted.
-- Rule 782 by Robert Price. Conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- Source: https://oeis.org/A284026
-- Moving coordinates follow @sunrulin123. The pairing argument follows
-- @V16-git, @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381503
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423439

/-!
A 71-state machine reads the binary digits of x,y in parallel, from
most to least significant. Its output bits give the four values at
(x,y) at times x+y+2d, d=0,1,2,3. A 175-state certificate for the
centre and its four neighbours proves the rule at every point. The
kernel evaluates the finite checks. None of the tables is assumed.

Put m=2n. At (2m,y) and (3m,y) with y<m the states agree, except for
two pairs at y=m-1 and y=m-2. In these pairs only bit 2 differs. The
inequality y+j<m excludes this bit at both exceptional positions.
-/
open OMA.S_oeis_a284026 (cell)
namespace A284026Thin
def f (b a l c m : Bool) : Bool :=
  (782 : Nat).testBit (b.toNat + 2*(a.toNat+l.toNat+c.toNat+m.toNat))

theorem twice : ∀ b a l c m : Bool, f (f b a l c m) a l c m = f b a l c m := by decide +kernel

theorem turn : ∀ b a l c m : Bool, f b a l c m = f b l a c m ∧
    f b a l c m = f b a l m c := by decide +kernel

abbrev Table := Nat → Nat → Nat → Bool

def lower (U : Table) (d x y : Nat) := if d = 0 then false else U (d-1) x y

def left (U : Table) (d x y : Nat) :=
  if x = 0 then lower U d (x+1) y else U d (x-1) y

def below (U : Table) (d x y : Nat) :=
  if y = 0 then lower U d x (y+1) else U d x (y-1)

def Law (U : Table) (K : Nat) : Prop :=
  U 0 0 0 = true ∧ ∀ d, d ≤ K → ∀ x y, 0 < x+y+d →
   U d x y = f (lower U d x y) (lower U d (x+1) y) (left U d x y)
              (lower U d x (y+1)) (below U d x y)

def Spec (U : Table) (K t : Nat) := ∀ i j : Int,
    (t < i.natAbs + j.natAbs → cell 782 t i j = false) ∧
    ∀ d p : Nat, d ≤ K → p ≤ 1 → t = i.natAbs + j.natAbs + 2*d + p →
      cell 782 t i j = U d i.natAbs j.natAbs

theorem outward {U K t} (ih : Spec U K t) (i j : Int) (d p : Nat)
    (hd : d ≤ K) (hp : p ≤ 1)
    (h : t + 2 = i.natAbs + j.natAbs + 2*d + p) :
    cell 782 t i j = lower U d i.natAbs j.natAbs := by
  unfold lower
  split
  · exact (ih i j).1 (by omega)
  · exact (ih i j).2 _ p (by omega) hp (by omega)

theorem step {U K t} (law : Law U K) (ih : Spec U K t) (i j : Int) (d p : Nat)
    (hd : d ≤ K) (hp : p ≤ 1)
    (h : t+1=i.natAbs+j.natAbs+2*d+p) :
    cell 782 (t+1) i j = U d i.natAbs j.natAbs := by
  let x := i.natAbs
  let y := j.natAbs
  have outX (r : Int) (a : r.natAbs = x+1) :
      cell 782 t r j = lower U d (x+1) y := by
    rw [outward ih r j d p hd hp (by unfold x at a; omega),a]
  have outY (r : Int) (a : r.natAbs = y+1) :
      cell 782 t i r = lower U d x (y+1) := by
    rw [outward ih i r d p hd hp (by unfold y at a; omega),a]
  have inX (r : Int) (a : x=0 → r.natAbs=x+1) (b : x≠0 → r.natAbs+1=x) :
      cell 782 t r j = left U d x y := by
    unfold left
    split
    · exact outX r (a (by assumption))
    · rename_i hx
      have v := b hx
      have w := (ih r j).2 d p hd hp (by unfold x at v; omega)
      rw [show r.natAbs=x-1 by omega] at w
      exact w
  have inY (r : Int) (a : y=0 → r.natAbs=y+1) (b : y≠0 → r.natAbs+1=y) :
      cell 782 t i r = below U d x y := by
    unfold below
    split
    · exact outY r (a (by assumption))
    · rename_i hy
      have v := b hy
      have w := (ih i r).2 d p hd hp (by unfold y at v; omega)
      rw [show r.natAbs=y-1 by omega] at w
      exact w
  have core : f (cell 782 t i j) (lower U d (x+1) y) (left U d x y)
      (lower U d x (y+1)) (below U d x y) = U d x y := by
    by_cases pos : 0 < x+y+d
    · have recu := law.2 d hd x y pos
      have hh : t+1=x+y+2*d+p := h
      rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
      · rw [outward ih i j d 1 hd (by decide) (by omega)]
        exact recu.symm
      · rw [(ih i j).2 d 0 hd (by decide) (by omega)]
        unfold x y at recu ⊢
        rw [recu,twice]
    · have hh : t+1=x+y+2*d+p := h
      have xx : x=0 := by omega
      have yy : y=0 := by omega
      have dd : d=0 := by omega
      have e : cell 782 t i j=U d x y := (ih i j).2 d 0 hd (by decide) (by omega)
      rw [e,xx,yy,dd,law.1]
      simp [lower,left,below];decide +kernel

  have semi : f (cell 782 t i j) (lower U d (x+1) y) (left U d x y)
      (cell 782 t i (j+1)) (cell 782 t i (j-1)) = U d x y := by
    by_cases hj : 0 ≤ j
    · rw [outY (j+1) (by unfold y; omega), inY (j-1) (by unfold y; omega) (by unfold y; omega)]
      exact core
    · rw [(turn _ _ _ _ _).2, outY (j-1) (by unfold y; omega),
         inY (j+1) (by unfold y; omega) (by unfold y; omega)]
      exact core
  change f (cell 782 t i j) (cell 782 t (i+1) j) (cell 782 t (i-1) j)
    (cell 782 t i (j+1)) (cell 782 t i (j-1)) = U d x y
  by_cases hi : 0 ≤ i
  · rw [outX (i+1) (by unfold x; omega), inX (i-1) (by unfold x; omega) (by unfold x; omega)]
    exact semi
  · rw [(turn _ _ _ _ _).1, outX (i-1) (by unfold x; omega),
       inX (i+1) (by unfold x; omega) (by unfold x; omega)]
    exact semi

theorem sound {U K} (law : Law U K) (t : Nat) : Spec U K t := by
  induction t with
  | zero =>
    intro i j
    constructor
    · intro h
      simp only [cell,decide_eq_false_iff_not]
      omega
    · intro d p _ _ e
      have a : i=0 := by omega
      have b : j=0 := by omega
      have c : d=0 := by omega
      rw [a,b,c]
      exact law.1.symm
  | succ t ih =>
    intro i j
    constructor
    · intro h
      change f (cell 782 t i j) (cell 782 t (i+1) j) (cell 782 t (i-1) j)
        (cell 782 t i (j+1)) (cell 782 t i (j-1)) = false
      rw [(ih i j).1 (by omega),(ih (i+1) j).1 (by omega),(ih (i-1) j).1 (by omega),
        (ih i (j+1)).1 (by omega),(ih i (j-1)).1 (by omega)]
      rfl
    · exact step law ih i j

end A284026Thin
namespace A284026Thin
variable {S : Type}
structure Machine (S : Type) where
  q : Nat → Nat → S
  step : S → Nat → Nat → S
  bit : S → Nat → Bool
  digits : ∀ x y a b : Nat, a ≤ 1 → b ≤ 1 →
      q (2*x+a) (2*y+b) = step (q x y) a b

structure Cross (S : Type) where
  c : S
  l : Option S
  r : S
  b : Option S
  u : S

def around (M : Machine S) (x y : Nat) : Cross S :=
  ⟨M.q x y,if x=0 then none else some (M.q (x-1) y),M.q (x+1) y,
   if y=0 then none else some (M.q x (y-1)),M.q x (y+1)⟩

def next (M : Machine S) (v : Cross S) (a h : Nat) : Cross S :=
  ⟨M.step v.c a h,
   if a=0 then v.l.map (fun s => M.step s 1 h) else some (M.step v.c 0 h),
   if a=0 then M.step v.c 1 h else M.step v.r 0 h,
   if h=0 then v.b.map (fun s => M.step s a 1) else some (M.step v.c a 0),
   if h=0 then M.step v.c a 1 else M.step v.u a 0⟩

theorem split (M : Machine S) (x y a h : Nat) (ha : a ≤ 1) (hh : h ≤ 1) :
    around M (2*x+a) (2*y+h) = next M (around M x y) a h := by
  unfold around next
  simp only [Cross.mk.injEq]
  refine ⟨M.digits x y a h ha hh,?_,?_,?_,?_⟩
  · rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · by_cases h0 : x=0
      · subst x; rfl
      simp only [if_neg h0,if_true, Option.map_some,if_neg (show 2*x+0≠0 by omega)]
      rw [show 2*x+0-1=2*(x-1)+1 by omega,M.digits _ _ 1 h (by decide) hh]
    · simp only [if_neg (show 1≠0 by decide),if_neg (show 2*x+1≠0 by omega)]
      rw [show 2*x+1-1=2*x+0 by omega,M.digits _ _ 0 h (by decide) hh]
  · rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · exact M.digits x y 1 h (by decide) hh
    · rw [show 2*x+1+1=2*(x+1)+0 by omega]
      exact M.digits (x+1) y 0 h (by decide) hh
  · rcases (show h=0 ∨ h=1 by omega) with rfl|rfl
    · by_cases h0 : y=0
      · subst y; rfl
      simp only [if_neg h0,if_true, Option.map_some,if_neg (show 2*y+0≠0 by omega)]
      rw [show 2*y+0-1=2*(y-1)+1 by omega,M.digits _ _ a 1 ha (by decide)]
    · simp only [if_neg (show 1≠0 by decide),if_neg (show 2*y+1≠0 by omega)]
      rw [show 2*y+1-1=2*y+0 by omega,M.digits _ _ a 0 ha (by decide)]
  · rcases (show h=0 ∨ h=1 by omega) with rfl|rfl
    · exact M.digits x y a 1 ha (by decide)
    · rw [show 2*y+1+1=2*(y+1)+0 by omega]
      exact M.digits x (y+1) a 0 ha (by decide)

theorem reachable (M : Machine S) (I : Cross S → Prop)
    (root : I (around M 0 0))
    (closed : ∀ v, I v → ∀ a b, a ≤ 1 → b ≤ 1 → I (next M v a b))
    (x y : Nat) : I (around M x y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases xx : x=0
    · subst x
      induction y using Nat.strongRecOn with
      | ind y hy =>
        by_cases yy : y=0
        · exact yy.symm ▸ root
        have z := closed _ (hy (y/2) (by omega)) 0 (y%2) (by decide) (by omega)
        rw [← split _ _ _ _ _ (by decide) (by omega),show 2*(y/2)+y%2=y by omega] at z
        exact z
    · have z := closed _ (ih (x/2) (by omega) (y/2)) (x%2) (y%2) (by omega) (by omega)
      rw [← split _ _ _ _ _ (by omega) (by omega),show 2*(x/2)+x%2=x by omega,
        show 2*(y/2)+y%2=y by omega] at z
      exact z

def Valid (M : Machine S) (K : Nat) (v : Cross S) : Prop :=
  (v.l = none → v.b = none → M.bit v.c 0 = true) ∧
  ∀ d, d ≤ K → (v.l ≠ none ∨ v.b ≠ none ∨ 0 < d) →
    let p := fun s => if d=0 then false else M.bit s (d-1)
    M.bit v.c d = f (p v.c) (p v.r) ((v.l.map (fun q => M.bit q d)).getD (p v.r))
      (p v.u) ((v.b.map (fun q => M.bit q d)).getD (p v.u))

theorem checker (M : Machine S) (K : Nat) (I : Cross S → Prop)
    (root : I (around M 0 0))
    (closed : ∀ v, I v → ∀ a b, a ≤ 1 → b ≤ 1 → I (next M v a b))
    (valid : ∀ v, I v → Valid M K v)
    (t : Nat) : Spec (fun d x y => M.bit (M.q x y) d) K t := by
  apply sound
  refine ⟨(valid _ root).1 rfl rfl,?_⟩
  intro d hd x y pos
  have e := (valid _ (reachable M I root closed x y)).2 d hd
  have a : (around M x y).l ≠ none ∨ (around M x y).b ≠ none ∨ 0 < d := by
    by_cases h : x=0
    · by_cases k : y=0
      · exact .inr (.inr (by omega))
      · exact .inr (.inl (by simp [around, k]))
    · exact .inl (by simp [around, h])
  have w := e a
  by_cases h : x=0 <;> by_cases k : y=0 <;>
      simpa [around,h,k,lower,left,below] using w

end A284026Thin

namespace A284026Thin
variable {S : Type}
def read (s : S) (tr : S → Nat → Nat → S) (x y : Nat) : S :=
  if h : x=0 ∧ y=0 then s else tr (read s tr (x/2) (y/2)) (x%2) (y%2)
termination_by x+y
decreasing_by omega

def ofTransitions (s : S) (tr : S → Nat → Nat → S) (ob : S → Nat → Bool)
    (pad : tr s 0 0 = s) : Machine S where
  q := read s tr
  step := tr
  bit := ob
  digits := by
    intro x y a b ha hb
    rw [read]
    split
    · have hx : x=0 := by omega
      have hy : y=0 := by omega
      have hx' : a=0 := by omega
      have hy' : b=0 := by omega
      subst x y a b
      rw [read]
      simp [pad]
    · rw [show (2*x+a)/2=x by omega,show (2*y+b)/2=y by omega,
          show (2*x+a)%2=a by omega,show (2*y+b)%2=b by omega]

end A284026Thin

namespace A284026Thin
namespace Strip3
deriving instance DecidableEq for Cross
/-
The four numbers below are little-endian tables, from low to high bits.
Each value uses 7 bits for a successor state, 4 for the four outputs,
7 for a cross entry (0 means absent), 8 for a successor cross.
Transition order at a state or cross is (0,0), (1,0), (0,1), (1,1).
The edges, cells and corners checks validate every entry used.
-/
def trans (i : Nat) := ((0x6119d2e5aea2aa890d4c282bdd2e70a5c384e994c2325203f24440907ca5ebc76e95aa70e14b83aa4dbc70e1c3870a54a970e1c3870e5ca832d91b52408f1068cd93160bd62e5ab15aa52a54b84e994c26119d2e70a5c383aa4dbc70e1c385aea2aa70e14b870e1c3870e5ca8890d4c282bdd2e7071ca84e98e25328501f2408f103260b96325203f24440900e182847ca5ebc70a54a976e95aa70e4e287070e3732d91b5328501f2408f103a70d9a3260b9624440901e3868c1628488060808068cd93160bd62e5ab15aa5270e284e98e2548291a2328501f2408f103a70d9a3260b962a5029324440901e3868c16284880e182840608080 : Nat) >>> (7*i)) % 128
def output (i : Nat) := ((0xaa0e00f10e00c008f1222c8248424808608f57799886007798f5897aaa0cb3dc3bd4ddf : Nat) >>> (4*i)) % 16
def record (i : Nat) := ((0x111caa770d82a76a97aa72e5cb908c4281040e3820c04b45025031588181142708a1104a9dbe72f5daa58a95b972a9cb97465d2152240845c0c18b05180814695f8b160d23e468c893780d82a5aa97ad54b152b5aa96aa54bdcaa72a953956e550654c13a80b0d4314ea1caf86a93b954ee182769e3b102bd8c58ec5cc35eee3aa76a97c372e5cb976e5caa72bdcb972a952a72a9cac382d51e56f4f3954797097a7153b38e5eaa72a9cb972e5eb9727230376b9eab5ce5dae7e055c676aa32a56e553b72e5cb956e553954a953972e5cb972e553954e553a54e9cba6eea0a90caa3c48a521c585122b95f0d54454a9dc304ee23084457c250c213986bddb03aeceaf86a9cb954e5cb954a951d54e953b74a8eb95ea5c9a3ae4d2a52e8e99748549d2a74c387460e9934689b82e60ec17454d38806899534d54c08255a4105009b18044112600831110a08850c1d38604142250a0410316080018cf85aa7eadebf72a9fbc46f5f2a76f953d54a952a72e553972a9cb97aa952a74a8eaa7cb01bb78f55bc72ede1e22ad63b3ab0eab5475dba72a94b934e9c9a56a4eba32750a9547551d72a9c393475c9a54e0e9d44752387490eb734a5b1a6adcd1370d923706919b63a85d2234e101a2689b1126b8183167d611222461e162c18a38244810858183000830182cdbb46b0193562d1aae6cc99b45acd6b204b5a3062457b150c18aa64bd6b03ab4eaf66b01ad5cc95ae54b571e22ad62d3ab0eab5a7569d54bd4aa347551a56a4e9d32750a90c7582750153284a9d41a5e98ea74475226049138b4a051a5002d2934c8d20b06900233a84ea2349901a2688d1052810a21e84fa0487d103268c893000c98c4044f83167c011587059d3cacd9e3474f16126ce1d2a70c1b3a60e9934a4b9a2064d13365cc19246071738181952c6ca162654b00025031500181143008a92265c8931048980284411200083114238c8f2080690183c8082e3470f0e3850d3e2878b184448c002c6041a2450b06280091c189071034288081c4002214307001810514083830824084000c2000a041030008001 : Nat) >>> (7*i)) % 128
def jump (i : Nat) := ((0x8f8e7fac8f8e7fac7f7f7f7f070663620341abaa1716a9a81312a76407066362827f81a4827f81a47f7f7f7f7d526e7c0b43094203a261a12ba0299f239e21440b4309428f8e7fac827f81a47f7f7f7f7f7f7f7f7f7f7f7f7b7a79ae777675ad88907f7f8f8e7fac989796959493929188907f7f8f8e7fac7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f5f5e5da6887f877f575655a5827f81a47f7f7f7f7f7f7f7f8c8b8a89887f877f86858483827f81a47f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7e7d526e7c7b7a79ae777675ad88907f7f8f8e7fac989796959493929188907f7f8f8e7f8d7f7f7f7f7f7f7f7f7f7f7f7e7f7f7f7e7e5a72587e5a72717d526e7c7d526ea34f4e4d4c474625244f4e4d6c6b1a6a186968676613126564070663620341abaa1716a9a81312a76407066362030261605f5e5da6887f877f575655a5827f81a47f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7e8c8b8a89887f877f86858483827f81807f7f7f7e7e5a72587e5a72717d526e7c7f7f7f7e7e5a72587e5a72717d526ea34f4e4d4c4b4a494847462524234521444f4e4d6c6b1a6a180b43094203a261a12ba0299f239e21440b430942034101403f3e3d3c3b3a399d3736359c9b9a9988989796959493929188907f7f8f8e7f8d8c8b8a89887f877f86858483827f81807f7f7f7e7e5a72587e5a72717d526e7c7b7a7978777675745b737271706f6e6d2f2e2d2c2b2a292827262524232221204f4e4d6c6b1a6a1869686766131265640f0e0d0c0b0a090807066362030261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847462524234521441f1e1d1c1b1a191817161514131211100f0e0d0c0b43094207060504034101403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 : Nat) >>> (8*i)) % 256

def tr (s a b : Nat) := trans (4*s+a+2*b)
def bit (s d : Nat) := (output s).testBit d
def M : Machine Nat := ofTransitions 0 tr bit (by decide +kernel)
def op (n : Nat) : Option Nat := if n=0 then none else some (n-1)
def tab (i : Nat) : Cross Nat :=
 ⟨record (5*i)-1,op (record (5*i+1)),record (5*i+2)-1,
  op (record (5*i+3)),record (5*i+4)-1⟩
def cert (i a b : Nat) := jump (4*i+a+2*b)
def I (v : Cross Nat) : Prop := ∃ i : Nat, i<175 ∧ v = tab i

def rootC : Cross Nat := ⟨0, none, tr 0 1 0, none, tr 0 0 1⟩
theorem start : M.q 0 0 = 0 := by
  change read 0 tr 0 0 = 0
  rw [read]; simp

theorem root : I (around M 0 0) := by
  have r := M.digits 0 0 1 0 (by decide) (by decide)
  have u := M.digits 0 0 0 1 (by decide) (by decide)
  rw [start] at r u
  refine ⟨0, by decide, ?_⟩
  have e : rootC = tab 0 := by decide +kernel
  rw [←e]
  unfold around
  change Cross.mk (M.q 0 0) none (M.q (2*0+1) (2*0+0)) none (M.q (2*0+0) (2*0+1)) = _
  rw [start,r,u]
  rfl

abbrev Works (i a b : Nat) : Prop :=
  cert i a b < 175 ∧ next M (tab i) a b = tab (cert i a b)

abbrev Check (i d : Nat) : Prop :=
  let v := tab i
  let p := fun s => if d=0 then false else M.bit s (d-1)
  (v.l ≠ none ∨ v.b ≠ none ∨ 0 < d) →
    M.bit v.c d = f (p v.c) (p v.r) ((v.l.map (fun q => M.bit q d)).getD (p v.r))
      (p v.u) ((v.b.map (fun q => M.bit q d)).getD (p v.u))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem edges : ∀ i : Fin 175, ∀ a b : Fin 2, Works i a b := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cells : ∀ i : Fin 175, ∀ d : Fin 4, Check i d := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem corners : ∀ i : Fin 175, (tab i).l = none → (tab i).b = none →
  M.bit (tab i).c 0 = true := by decide +kernel

theorem closed : ∀ v, I v → ∀ a b, a ≤ 1 → b ≤ 1 → I (next M v a b) := by
  rintro _ ⟨i,hi,rfl⟩ a b ha hb
  have e := edges ⟨i,hi⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
  exact ⟨cert i a b,e⟩

theorem valid : ∀ v, I v → Valid M 3 v := by
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨corners ⟨i,hi⟩,?_⟩
  intro d hd
  exact cells ⟨i,hi⟩ ⟨d,by omega⟩

theorem correct (t : Nat) : Spec (fun d x y => M.bit (M.q x y) d) 3 t :=
  checker M 3 I root closed valid t

abbrev Fits (size y a b : Nat) : Prop :=
  a=b ∨ (y+2=size ∧ a=34 ∧ b=53) ∨ (y+1=size ∧ a=10 ∧ b=54)

def block (a y : Nat) : Nat :=
  tr (tr (tr a 0 (y/4%2)) 0 (y/2%2)) 0 (y%2)

theorem first (x y : Nat) (hy : y < 8) : M.q (8*x) y = block (M.q x 0) y := by
  have h := M.digits x 0 0 (y/4%2) (by omega) (by omega)
  rw [show 2*0+y/4%2=y/4 by omega] at h
  have k := M.digits (2*x+0) (y/4) 0 (y/2%2) (by omega) (by omega)
  rw [show 2*(y/4)+y/2%2=y/2 by omega,h] at k
  have l := M.digits (2*(2*x+0)+0) (y/2) 0 (y%2) (by omega) (by omega)
  rw [show 2*(y/2)+y%2=y by omega,show 2*(2*(2*x+0)+0)+0=8*x by omega,k] at l
  exact l

theorem seed : ∀ y : Fin 8, Fits 8 y (block 4 y) (block 5 y) := by decide +kernel

theorem grow (n y a b r : Nat) (ok : Fits n y a b) (hr : r ≤ 1) :
    Fits (2*n) (2*y+r) (tr a 0 r) (tr b 0 r) := by
  rcases ok with h|⟨hg,rfl,rfl⟩|⟨hg,rfl,rfl⟩
  · exact .inl (by rw [h])
  · left
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact .inr (.inl ⟨by omega,by decide +kernel,by decide +kernel⟩)
    · exact .inr (.inr ⟨by omega,by decide +kernel,by decide +kernel⟩)

theorem pair (k y : Nat) (hy : y<8*2^k) :
    let m := 8*2^k
    Fits m y (M.q (2*m) y) (M.q (3*m) y) := by
  dsimp only
  induction k generalizing y with
  | zero =>
    have q : M.q 1 0 = 1 := by
      have z := M.digits 0 0 1 0 (by decide) (by decide)
      rw [start] at z
      exact z.trans (by change tr 0 1 0 = 1; decide +kernel)
    have l : M.q 2 0 = 4 := by
      have z := M.digits 1 0 0 0 (by decide) (by decide)
      rw [q] at z
      exact z.trans (by change tr 1 0 0 = 4; decide +kernel)
    have r : M.q 3 0 = 5 := by
      have z := M.digits 1 0 1 0 (by decide) (by decide)
      rw [q] at z
      exact z.trans (by change tr 1 1 0 = 5; decide +kernel)
    change Fits 8 y (M.q (8*2) y) (M.q (8*3) y)
    rw [first _ _ hy,first _ _ hy,l,r]
    exact seed ⟨y,hy⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hy ⊢
    have v := grow (8*2^k) (y/2) _ _ (y%2) (ih (y/2) (by omega)) (by omega)
    have l := M.digits (2*(8*2^k)) (y/2) 0 (y%2) (by decide) (by omega)
    have r := M.digits (3*(8*2^k)) (y/2) 0 (y%2) (by decide) (by omega)
    rw [show 2*(y/2)+y%2=y by omega] at l r v
    rw [show 2*(2*(8*2^k))+0=2*(8*(2^k*2)) by omega] at l
    rw [show 2*(3*(8*2^k))+0=3*(8*(2^k*2)) by omega] at r
    rw [l,r,show 8*(2^k*2)=2*(8*2^k) by omega]
    exact v

theorem readout (m y a b j : Nat) (ok : Fits m y a b) (hj : j ≤ 3) (hy : y+j < m) :
    M.bit b j = M.bit a j := by
  rcases ok with h|⟨hg,rfl,rfl⟩|⟨hg,rfl,rfl⟩
  · rw [h]
  · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel
  · have : j=0 := by omega
    subst j
    decide +kernel

theorem all (k : Nat) :
    let n := 8*2^k
    ∀ i j : Nat, 1 ≤ j → j ≤ 3 → j < i → n ≤ i → i < 2*n →
      cell 782 (6*n+i+j) (6*n:Nat) ((i:Int)-j) = cell 782 (4*n+i+j) (4*n:Nat) ((i:Int)-j) := by
  intro n i j _ hj hji _ hi
  have p := pair (k+1) (i-j) (by rw [Nat.pow_succ]; unfold n at hi; omega)
  dsimp only at p
  rw [show 8*2^(k+1)=2*n by unfold n;rw [Nat.pow_succ];omega] at p
  have z := readout _ _ _ _ j p hj (by omega)
  have g (a : Nat) :
      cell 782 (a+i+j) a ((i:Int)-j) = M.bit (M.q a (i-j)) j := by
    have u := (correct (a+i+j) a ((i:Int)-j)).2 j 0 hj (by decide) (by omega)
    rw [show ((a:Nat):Int).natAbs=a by omega,
      show ((i:Int)-j).natAbs=i-j by omega] at u
    exact u
  rw [g,g, show 6*n=3*(2*n) by omega,show 4*n=2*(2*n) by omega]
  exact z

end Strip3
end A284026Thin

theorem OMA.solution : OMA.R_oeis_a284026_R3_H1_R1_H1_R1.H2 := A284026Thin.Strip3.all
