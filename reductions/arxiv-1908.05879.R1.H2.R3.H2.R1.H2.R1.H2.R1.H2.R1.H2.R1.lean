import OMAReductions.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Tall directions in saturated trees at heights at least nine

The height is h = k + 1. Write f for the tall directions and n for
the neighbors of the center in S. A change of marking preserves the
tips and minimizes the total at depth k. For a direction a, p a i
counts the new marks in that direction at depth i.

The first lemma either resolves the interior or supplies such a
marking with the stated restrictions on every direction. The second
lemma is the remaining case with these restrictions in force.
-/

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let h := k+1
  let s := fun (A : Finset V) a b => A.filter fun x => d a x+1=d b x
  let r := fun (R : Finset V) x => R.val.map (d x)
  let e := fun (A : Finset V) a R => ∀ x∈A,∀ y∈A,d a x=d a y→ r R x=r R y→x=y
  let g := fun (A : Finset V) a => a∈A∧∀ x∈A,∀ y,d a y+d y x=d a x→y∈A
  let t := fun (A : Finset V) a i => (∀ x∈A,d a x≤ i)∧∃ x∈A,d a x=i
  let n := fun b => b∈S∧G.Adj c b
  let f := fun b => b∈S∧G.Adj c b∧∃ x∈s S b c,d c x=h
  G.IsTree→8≤k→ g S c→
  (∀ A : Finset V,A.card<S.card→∀ a i,g A a→t A a (i+1)→
    (∃ R⊆A,e A a R)→
    (∃ R⊆A,a∉R∧e A a R∧(∃ x∈R,d a x=i+1)∧
      R.card+(i+1)≤A.card∧(i+2<A.card→R.card+(i+1)<A.card))∧
    ((∃ b∈A,G.Adj a b∧t (s A a b) a (i+1)∧t (s A b a) b i)→
      ∃ R⊆A,a∉R∧e A a R∧R.card+2*(i+1)≤A.card+1))→
  (∀ x∈S,d c x≤h)→(∃ a b z,a≠b∧a≠z∧b≠z∧f a∧f b∧f z)→
  (∀ R⊆S,e S c R→∀ z∈S,d c z=h→∀ p,G.Adj p z→d c p=k→∃ v∈R,G.Adj p v∧d c v=h)→
  (∀ b,f b→∀ U⊆s S b c,e (s S b c) b U→∃ w∈U,k≤d c w)→
  ∀ W⊆S,e S c W→
  (¬∃ x∈S,∃ y∈S,d c x=k∧d c y=k∧d x y=2*k∧
    ∀ w∈W,d c w=h→d x w=k+h∧d y w=k+h)→
  (∃ U⊆S,e S c U∧
    (∀ x∈S,d c x=h→(x∈U↔x∈W))∧
    (∀ A⊆S,e S c A→(∀ x∈S,d c x=h→(x∈A↔x∈U))→(r U c).count k≤(r A c).count k)∧
    let p := fun a i => (r (s U a c) c).count i
    (∀ a,n a→∃ x∈s S a c,k≤d c x)∧
    (∀ a,n a→¬f a→2≤p a k∧
      (∀ A⊆s S a c,e (s S a c) a A→(r A c).count k=p a k∧(r A c).count (k-1)=p a (k-1))∧
      ∀ b,f b→p b h=1∧∃ z,f z∧z≠b∧p z k=p b k)∧
    (∀ a b z,f a→f b→f z→p a h=1→∃ x,f x∧x≠a∧x≠b∧x≠z)∧
    ∀ a b,f a→f b→p a h<p b h→
      9≤k∧4≤p a h∧(∀ x,f x→x≠a→p x h=p b h)∧
      (∀ l,(l+2)*(p b h-p a h)≤2*p a h+2^(l+1))∧
      (∀ i≤5,∃ z∈S,d c z=i+1∧∀ x∈s S a c,k+i≤d c x+7→d z x+(i+1)=d c x)∧
      ((∃ z∈S,d c z=7∧∀ x∈s U a c,d c x=h→d z x+7=h)∨
        ∃ z,f z∧z≠a∧z≠b∧p z k=p b k∧∀ x,f x→x=a∨x=b∨x=z)) ∨
  ∃ U⊆S,c∉U∧(∀ x∈S,d c x=h→(x∈U↔x∈W))∧
    (∀ x∈S,∀ y∈S,d c x≤k→d c x=d c y→ r U x=r U y→x=y)∧U.card+2*h≤S.card+1

def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let h := k+1
  let s := fun (A : Finset V) a b => A.filter fun x => d a x+1=d b x
  let r := fun (R : Finset V) x => R.val.map (d x)
  let e := fun (A : Finset V) a R => ∀ x∈A,∀ y∈A,d a x=d a y→ r R x=r R y→x=y
  let g := fun (A : Finset V) a => a∈A∧∀ x∈A,∀ y,d a y+d y x=d a x→y∈A
  let t := fun (A : Finset V) a i => (∀ x∈A,d a x≤ i)∧∃ x∈A,d a x=i
  let n := fun b => b∈S∧G.Adj c b
  let f := fun b => b∈S∧G.Adj c b∧∃ x∈s S b c,d c x=h
  G.IsTree→8≤k→ g S c→
  (∀ A : Finset V,A.card<S.card→∀ a i,g A a→t A a (i+1)→
    (∃ R⊆A,e A a R)→
    (∃ R⊆A,a∉R∧e A a R∧(∃ x∈R,d a x=i+1)∧
      R.card+(i+1)≤A.card∧(i+2<A.card→R.card+(i+1)<A.card))∧
    ((∃ b∈A,G.Adj a b∧t (s A a b) a (i+1)∧t (s A b a) b i)→
      ∃ R⊆A,a∉R∧e A a R∧R.card+2*(i+1)≤A.card+1))→
  (∀ x∈S,d c x≤h)→(∃ a b z,a≠b∧a≠z∧b≠z∧f a∧f b∧f z)→
  (∀ R⊆S,e S c R→∀ z∈S,d c z=h→∀ p,G.Adj p z→d c p=k→∃ v∈R,G.Adj p v∧d c v=h)→
  (∀ b,f b→∀ U⊆s S b c,e (s S b c) b U→∃ w∈U,k≤d c w)→
  ∀ W⊆S,e S c W→
  (¬∃ x∈S,∃ y∈S,d c x=k∧d c y=k∧d x y=2*k∧
    ∀ w∈W,d c w=h→d x w=k+h∧d y w=k+h)→
  (∃ U⊆S,e S c U∧
    (∀ x∈S,d c x=h→(x∈U↔x∈W))∧
    (∀ A⊆S,e S c A→(∀ x∈S,d c x=h→(x∈A↔x∈U))→(r U c).count k≤(r A c).count k)∧
    let p := fun a i => (r (s U a c) c).count i
    (∀ a,n a→∃ x∈s S a c,k≤d c x)∧
    (∀ a,n a→¬f a→2≤p a k∧
      (∀ A⊆s S a c,e (s S a c) a A→(r A c).count k=p a k∧(r A c).count (k-1)=p a (k-1))∧
      ∀ b,f b→p b h=1∧∃ z,f z∧z≠b∧p z k=p b k)∧
    (∀ a b z,f a→f b→f z→p a h=1→∃ x,f x∧x≠a∧x≠b∧x≠z)∧
    ∀ a b,f a→f b→p a h<p b h→
      9≤k∧4≤p a h∧(∀ x,f x→x≠a→p x h=p b h)∧
      (∀ l,(l+2)*(p b h-p a h)≤2*p a h+2^(l+1))∧
      (∀ i≤5,∃ z∈S,d c z=i+1∧∀ x∈s S a c,k+i≤d c x+7→d z x+(i+1)=d c x)∧
      ((∃ z∈S,d c z=7∧∀ x∈s U a c,d c x=h→d z x+7=h)∨
        ∃ z,f z∧z≠a∧z≠b∧p z k=p b k∧∀ x,f x→x=a∨x=b∨x=z)) →
  ∃ U⊆S,c∉U∧(∀ x∈S,d c x=h→(x∈U↔x∈W))∧
    (∀ x∈S,∀ y∈S,d c x≤k→d c x=d c y→ r U x=r U y→x=y)∧U.card+2*h≤S.card+1

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro low high V inst G S c k d h s r e f sat g t T hk gs sm ht tr sa ar W sw ew sh p shape w hc
  have hold (b) (l : f b) (U) (u : U ⊆ s S b c) (ed : e (s S b c) b U) :=
    (ar b l U u ed).1
  rcases low V G S c k T hc.1 gs sm ht tr sa hold W sw ew sh with h|h
  · exact high V G S c k T hc.1 gs sm ht tr sa hold W sw ew sh h
  exact h

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
