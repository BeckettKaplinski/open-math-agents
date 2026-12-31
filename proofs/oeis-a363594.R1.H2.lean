import OMAReductions.R_oeis_a363594_R1

-- A363594。下方 A359804 的有限状态计算及计数界改编自 @wzwzwz9394
-- 在 lefttosolve2/open-math-agents 的 proofs/oeis-a361504.lean (c4641b68)。
-- 这里只需 2 的选取界和大素数步骤的互素性，无须证明整个排列性质。
namespace Replay
inductive R where
  | st (a b c d e f g h i : Nat)
  deriving DecidableEq
noncomputable def adv3 (c : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add c 3)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 6)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 9)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 12)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 15)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 18)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 21)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 24)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 27)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 30)) (fun _ _ => 0) (Nat.sub (Nat.gcd (Nat.add c 30) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 27) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 24) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 21) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 18) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 15) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 12) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 9) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 6) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 3) 385) 1))
noncomputable def adv5 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add d 5)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 10)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 15)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 20)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 25)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 30)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 35)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 40)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 45)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 50)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 50) 7) (Nat.sub (Nat.add d 50) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 50) 11) (Nat.sub (Nat.add d 50) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 45) 7) (Nat.sub (Nat.add d 45) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 45) 11) (Nat.sub (Nat.add d 45) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 40) 7) (Nat.sub (Nat.add d 40) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 40) 11) (Nat.sub (Nat.add d 40) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 35) 7) (Nat.sub (Nat.add d 35) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 35) 11) (Nat.sub (Nat.add d 35) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 30) 7) (Nat.sub (Nat.add d 30) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 30) 11) (Nat.sub (Nat.add d 30) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 25) 7) (Nat.sub (Nat.add d 25) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 25) 11) (Nat.sub (Nat.add d 25) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 20) 7) (Nat.sub (Nat.add d 20) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 20) 11) (Nat.sub (Nat.add d 20) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 15) 7) (Nat.sub (Nat.add d 15) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 15) 11) (Nat.sub (Nat.add d 15) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 10) 7) (Nat.sub (Nat.add d 10) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 10) 11) (Nat.sub (Nat.add d 10) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 5) 7) (Nat.sub (Nat.add d 5) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 5) 11) (Nat.sub (Nat.add d 5) f)))))
noncomputable def adv7 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add e 7)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 14)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 21)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 28)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 35)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 42)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 49)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 56)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 63)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 70)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 70) 5) (Nat.sub (Nat.add e 70) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 70) 11) (Nat.sub (Nat.add e 70) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 63) 5) (Nat.sub (Nat.add e 63) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 63) 11) (Nat.sub (Nat.add e 63) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 56) 5) (Nat.sub (Nat.add e 56) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 56) 11) (Nat.sub (Nat.add e 56) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 49) 5) (Nat.sub (Nat.add e 49) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 49) 11) (Nat.sub (Nat.add e 49) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 42) 5) (Nat.sub (Nat.add e 42) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 42) 11) (Nat.sub (Nat.add e 42) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 35) 5) (Nat.sub (Nat.add e 35) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 35) 11) (Nat.sub (Nat.add e 35) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 28) 5) (Nat.sub (Nat.add e 28) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 28) 11) (Nat.sub (Nat.add e 28) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 21) 5) (Nat.sub (Nat.add e 21) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 21) 11) (Nat.sub (Nat.add e 21) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 14) 5) (Nat.sub (Nat.add e 14) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 14) 11) (Nat.sub (Nat.add e 14) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 7) 5) (Nat.sub (Nat.add e 7) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 7) 11) (Nat.sub (Nat.add e 7) f)))))
noncomputable def adv11 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add f 11)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 22)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 33)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 44)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 55)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 66)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 77)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 88)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 99)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 110)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 110) 5) (Nat.sub (Nat.add f 110) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 110) 7) (Nat.sub (Nat.add f 110) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 99) 5) (Nat.sub (Nat.add f 99) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 99) 7) (Nat.sub (Nat.add f 99) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 88) 5) (Nat.sub (Nat.add f 88) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 88) 7) (Nat.sub (Nat.add f 88) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 77) 5) (Nat.sub (Nat.add f 77) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 77) 7) (Nat.sub (Nat.add f 77) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 66) 5) (Nat.sub (Nat.add f 66) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 66) 7) (Nat.sub (Nat.add f 66) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 55) 5) (Nat.sub (Nat.add f 55) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 55) 7) (Nat.sub (Nat.add f 55) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 44) 5) (Nat.sub (Nat.add f 44) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 44) 7) (Nat.sub (Nat.add f 44) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 33) 5) (Nat.sub (Nat.add f 33) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 33) 7) (Nat.sub (Nat.add f 33) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 22) 5) (Nat.sub (Nat.add f 22) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 22) 7) (Nat.sub (Nat.add f 22) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 11) 5) (Nat.sub (Nat.add f 11) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 11) 7) (Nat.sub (Nat.add f 11) e)))))
noncomputable def adv13 (g : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add g 13)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 26)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 39)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 52)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 65)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 78)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 91)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 104)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 117)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 130)) (fun _ _ => 0) (Nat.sub (Nat.gcd (Nat.add g 130) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 117) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 104) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 91) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 78) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 65) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 52) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 39) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 26) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 13) 1155) 1))
noncomputable def step (s : R) : R :=
 R.rec (motive := fun _ => R) (fun a b c d e f g h i =>
   let t := Nat.mul a b
   (Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) (R.st b 1 c d e f g h (Nat.add i 1)) (fun _ _ => let u := adv13 g; R.st b u c d e f u h i) (Nat.mod t 13))) (fun _ _ => let u := adv11 d e f; R.st b u c d e u g h i) (Nat.mod t 11))) (fun _ _ => let u := adv7 d e f; R.st b u c d u f g h i) (Nat.mod t 7))) (fun _ _ => let u := adv5 d e f; R.st b u c u e f g h i) (Nat.mod t 5))) (fun _ _ => let u := adv3 c; R.st b u u d e f g h i) (Nat.mod t 3))) (fun _ _ => R.st b 2 c d e f g (Nat.add h 1) i) (Nat.mod t 2))) s

noncomputable def run (k : Nat) (s : R) : R :=
 Nat.rec (motive := fun _ => R → R) step (fun _ f x => f (f x)) k s

end Replay

namespace Replay

noncomputable def seek (f : ℕ → ℕ) (p x j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.rec (motive := fun _ => ℕ) (x+p*j)
      (fun _ _ => seek f p x (j+1) n) (f (x+p*j))

def legal (f : ℕ → ℕ) (p x y : ℕ) : Prop :=
  (∃ i : ℕ, 1 ≤ i ∧ i ≤ 10 ∧ y = x+p*i) ∧ f y = 0 ∧
    (∀ i : ℕ, 1 ≤ i → f (x+p*i) = 0 → y ≤ x+p*i)

lemma seek_good (f : ℕ → ℕ) (p x j n : ℕ)
    (h : ∃ i, j ≤ i ∧ i < j+n ∧ f (x+p*i) = 0) :
    (∃ i : ℕ, j ≤ i ∧ i < j+n ∧ seek f p x j n = x+p*i) ∧
     f (seek f p x j n) = 0 ∧
    (∀ i : ℕ, j ≤ i → f (x+p*i) = 0 → seek f p x j n ≤ x+p*i) := by
  induction n generalizing j with
  | zero => obtain ⟨i,h1,h2,_⟩ := h; omega
  | succ n ih =>
    rw [seek]
    cases he : f (x+p*j) with
    | zero =>
      exact ⟨⟨j, le_rfl, by omega, rfl⟩, he, fun _ hi _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _⟩
    | succ k =>
      obtain ⟨i,h1,h2,hi⟩ := h
      have hij : j ≠ i := by rintro rfl; omega
      obtain ⟨⟨l,hl,hl',heq⟩,h0,hm⟩ := ih (j+1) ⟨i, by omega, by omega, hi⟩
      refine ⟨⟨l,by omega,by omega,heq⟩,h0,fun u hu hz => hm u ?_ hz⟩
      have : j ≠ u := by rintro rfl; omega
      omega

lemma seek_legal (f : ℕ → ℕ) (p x : ℕ) (h : ∃ i, 1 ≤ i ∧ i ≤ 10 ∧ f (x+p*i)=0) :
    legal f p x (seek f p x 1 10) := by
  obtain ⟨i,hi,hu,he⟩ := h
  obtain ⟨⟨l,hl,hl',eq⟩,h0,hm⟩ := seek_good f p x 1 10 ⟨i,hi,by omega,he⟩
  exact ⟨⟨l,hl,by omega,eq⟩,h0,hm⟩

def solo (m y : ℕ) := Nat.sub (Nat.gcd y m) 1
def duo (q r b c y : ℕ) := Nat.add (Nat.sub 1 (Nat.add (Nat.mod y q) (Nat.sub y b)))
       (Nat.sub 1 (Nat.add (Nat.mod y r) (Nat.sub y c)))

lemma wheel (p m x : ℕ) (hm : 0 < m)
    (h : ∀ u : Fin m, ∃ i : Fin 10, Nat.gcd (u.val + p*(i.val+1)) m = 1) :
    ∃ i, 1 ≤ i ∧ i ≤ 10 ∧ Nat.gcd (x+p*i) m=1 := by
  obtain ⟨i,hi⟩ := h ⟨x%m, Nat.mod_lt _ hm⟩
  refine ⟨i.val+1,by omega,by omega,?_⟩
  change Nat.gcd (x%m + p*(i.val+1)) m = 1 at hi
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, Nat.mod_mod] at hi
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod]
  exact hi


lemma both (q r y b c : ℕ) (hq : 1 < q) (hr : 1 < r) (hy : y.gcd (q*r) = 1) :
    duo q r b c y = 0 := by
  have h1 : y % q ≠ 0 := by
    intro h
    have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_mul_right q r)
    rw [hy] at t
    exact (Nat.not_le_of_lt hq) (Nat.le_of_dvd (by decide) t)
  have h2 : y % r ≠ 0 := by
    intro h
    have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_mul_left r q)
    rw [hy] at t
    exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd (by decide) t)
  unfold duo
  change 1 - (y % q + (y-b)) + (1 - (y % r + (y-c))) = 0
  omega

lemma translate {f g : ℕ → ℕ} {p x y z a : ℕ}
    (hf : legal f p x y) (hg : legal g p (x+a) z) (he : ∀ i, g (i+a) = f i) :
    z = y + a := by
  obtain ⟨⟨i,hi,_,rfl⟩,hfy,hm⟩ := hf
  obtain ⟨⟨j,hj,_,rfl⟩,hgz,hn⟩ := hg
  rw [Nat.add_right_comm,he] at hgz
  have h := hm j hj hgz
  have l := hn i hi (by rw [Nat.add_right_comm,he,hfy])
  omega

lemma modShift (x m a : ℕ) (h : m ∣ a) : (x+a)%m = x%m := by
  obtain ⟨t,rfl⟩ := h
  exact Nat.add_mul_mod_self_left _ _ _

lemma soloShift (m a : ℕ) (h : m ∣ a) (i : ℕ) : solo m (i+a) = solo m i := by
  obtain ⟨t,rfl⟩ := h
  unfold solo
  rw [Nat.gcd_add_mul_left_left]

lemma duoShift (q r b c a : ℕ) (hq : q ∣ a) (hr : r ∣ a) (i : ℕ) :
    duo q r (b+a) (c+a) (i+a) = duo q r b c i := by
  change 1 - ((i+a)%q + (i+a-(b+a))) + (1 - ((i+a)%r+(i+a-(c+a)))) =
    1 - (i%q + (i-b)) + (1 - (i%r+(i-c)))
  rw [modShift i q a hq,modShift i r a hr,Nat.add_sub_add_right,Nat.add_sub_add_right]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv3_legal (c : ℕ) : legal (solo 385) 3 c (adv3 c) := by
  change legal _ _ _ (seek (solo 385) 3 c 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 3 385 c (by decide) (by decide +kernel)
  exact ⟨i,a,b,by simp [solo,h]⟩
theorem adv3_shift (c t : ℕ) :
    adv3 (c + (277*30030)*t) = adv3 c + (277*30030)*t := by
  apply translate (adv3_legal c) (adv3_legal (c + (277*30030)*t))
  exact soloShift 385 _ (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv5_legal (d e f : ℕ) : legal (duo 7 11 e f) 5 d (adv5 d e f) := by
  change legal _ _ _ (seek (duo 7 11 e f) 5 d 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 5 77 d (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 7 11 _ _ _ (by decide) (by decide) h⟩
theorem adv5_shift (d e f t : ℕ) :
    adv5 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv5 d e f + (404*30030)*t := by
  apply translate (adv5_legal d e f) (adv5_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 7 11 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv7_legal (d e f : ℕ) : legal (duo 5 11 d f) 7 e (adv7 d e f) := by
  change legal _ _ _ (seek (duo 5 11 d f) 7 e 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 7 55 e (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 5 11 _ _ _ (by decide) (by decide) h⟩
theorem adv7_shift (d e f t : ℕ) :
    adv7 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv7 d e f + (404*30030)*t := by
  apply translate (adv7_legal d e f) (adv7_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 5 11 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv11_legal (d e f : ℕ) : legal (duo 5 7 d e) 11 f (adv11 d e f) := by
  change legal _ _ _ (seek (duo 5 7 d e) 11 f 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 11 35 f (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 5 7 _ _ _ (by decide) (by decide) h⟩
theorem adv11_shift (d e f t : ℕ) :
    adv11 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv11 d e f + (404*30030)*t := by
  apply translate (adv11_legal d e f) (adv11_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 5 7 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv13_legal (g : ℕ) : legal (solo 1155) 13 g (adv13 g) := by
  change legal _ _ _ (seek (solo 1155) 13 g 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 13 1155 g (by decide) (by decide +kernel)
  exact ⟨i,a,b,by simp [solo,h]⟩
theorem adv13_shift (g t : ℕ) :
    adv13 (g + (226*30030)*t) = adv13 g + (226*30030)*t := by
  apply translate (adv13_legal g) (adv13_legal (g + (226*30030)*t))
  exact soloShift 1155 _ (dvd_mul_of_dvd_left (by decide) _)

end Replay

namespace Replay
lemma iteR (a b : R) (n : ℕ) :
    Nat.rec (motive := fun _ => R) a (fun _ _ => b) n = if n = 0 then a else b := by
  cases n <;> rfl

theorem step_eq (a b c d e f g h i : ℕ) :
    step (.st a b c d e f g h i) =
      if (a*b)%2 ≠ 0 then R.st b 2 c d e f g (h+1) i
      else if (a*b)%3 ≠ 0 then R.st b (adv3 c) (adv3 c) d e f g h i
      else if (a*b)%5 ≠ 0 then R.st b (adv5 d e f) c (adv5 d e f) e f g h i
      else if (a*b)%7 ≠ 0 then R.st b (adv7 d e f) c d (adv7 d e f) f g h i
      else if (a*b)%11 ≠ 0 then R.st b (adv11 d e f) c d e (adv11 d e f) g h i
      else if (a*b)%13 ≠ 0 then R.st b (adv13 g) c d e f (adv13 g) h i
      else R.st b 1 c d e f g h (i+1) := by
  simp only [step, iteR, Nat.mul_eq, Nat.add_eq, ne_eq, ite_not]
  rfl

end Replay
namespace Replay
def Safe (n : ℕ) : R → Prop
  | .st _ _ c d e f g h i =>
    1020*n < 1000*c ∧ 1000*c < 1200*n ∧ 1450*n < 1000*d ∧ 1000*d < 1620*n ∧
    1450*n < 1000*e ∧ 1000*e < 1620*n ∧ 1450*n < 1000*f ∧ 1000*f < 1620*n ∧
    800*n < 1000*g ∧ 1000*g < 980*n ∧ 192*721*n+5553000 < 1001000*h ∧
    1001000*h+1357000 < 192*770*n ∧ 10000*i < 59*n ∧ (n ≤ 50000 → 10000*i < 58*n)
end Replay
namespace Replay
theorem iter_run (k : ℕ) (s : R) : step^[2^k] s = run k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_two,Function.iterate_add_apply, ih,ih]
    rfl
theorem join {a b c : R} {m n l : ℕ}
    (h : step^[m] a = b) (g : step^[n] b = c) (e : l = n+m) : step^[l] a = c := by
  rw [e, Function.iterate_add_apply,h,g]
theorem bridge {a b : R} {k n : ℕ}
    (h : run k a = b) (e : n = 2^k) : step^[n] a = b := by
  rw [e,iter_run,h]
end Replay
namespace Replay
def rises : R → R → Prop
 | .st _ _ c d e f g h i, .st _ _ C D E F G H I =>
  c ≤ C ∧ d ≤ D ∧ e ≤ E ∧ f ≤ F ∧ g ≤ G ∧ h ≤ H ∧ i ≤ I

lemma rises_trans {a b c : R} (h : rises a b) (g : rises b c) : rises a c := by
  cases a; cases b; cases c
  simp only [rises] at *
  rcases h with ⟨_,_,_,_,_,_,_⟩
  rcases g with ⟨_,_,_,_,_,_,_⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

lemma rise_of_good {p x y : ℕ} {f : ℕ → ℕ} (h : legal f p x y) : x ≤ y := by
  obtain ⟨i,_,_,rfl⟩ := h.1
  omega

lemma rise_step (s : R) : rises s (step s) := by
  cases s with
  | st a b c d e f g h i =>
    have h3 := rise_of_good (adv3_legal c)
    have h5 := rise_of_good (adv5_legal d e f)
    have h7 := rise_of_good (adv7_legal d e f)
    have h11 := rise_of_good (adv11_legal d e f)
    have h13 := rise_of_good (adv13_legal g)
    rw [step_eq]
    repeat' first | split | simp only [rises,le_refl, and_true,h3,h5,h7,h11,h13,Nat.le_succ]

lemma rise_many (s : R) (m : ℕ) : rises s (step^[m] s) := by
  induction m with
  | zero => cases s; simp [rises]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact rises_trans ih (rise_step _)

def guard (n m : ℕ) : R → R → Bool
  | .st _ _ c d e f g h _, .st _ _ C D E F G H I =>
    decide (1020*m < 1000*c ∧ 1000*C < 1200*n ∧ 1450*m < 1000*d ∧ 1000*D < 1620*n ∧
      1450*m < 1000*e ∧ 1000*E < 1620*n ∧ 1450*m < 1000*f ∧ 1000*F < 1620*n ∧
      800*m < 1000*g ∧ 1000*G < 980*n ∧ 192*721*m+5553000 < 1001000*h ∧
      1001000*H+1357000 < 192*770*n ∧ 10000*I < 59*n ∧ (n ≤ 50000 → 10000*I < 58*n))

set_option maxHeartbeats 1000000 in
lemma guard_safe {s u z : R} {n i m : ℕ}
    (lo : n ≤ i) (hi : i ≤ m) (hs : rises s u) (hz : rises u z) (hg : guard n m s z = true) :
    Safe i u := by
  cases s; cases u; cases z
  simp only [guard,decide_eq_true_eq,rises,Safe] at *
  rcases hs with ⟨_,_,_,_,_,_,_⟩
  rcases hz with ⟨_,_,_,_,_,_,_⟩
  rcases hg with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,fun hh => ?_⟩
  have := hl (by omega)
  omega

structure Span (n m : ℕ) (s z : R) : Prop where
  le : n ≤ m
  eq : step^[m-n] s = z
  safe : ∀ i, n ≤ i → i ≤ m → Safe i (step^[i-n] s)

lemma leaf (n m : ℕ) {k : ℕ} {s z : R}
    (h : run k s = z) (e : n + 2^k = m) (hg : guard n m s z = true) : Span n m s z := by
  have he : step^[m-n] s = z := by rw [show m-n=2^k by rw [← e, Nat.add_sub_cancel_left],iter_run,h]
  refine ⟨e ▸ Nat.le_add_right n (2^k),he,fun i hi hj => guard_safe hi hj (rise_many s _) ?_ hg⟩
  rw [← he,show m-n = m-i+(i-n) by omega, Function.iterate_add_apply]
  exact rise_many _ _

lemma glue {n m l : ℕ} {s z y : R} (a : Span n m s z) (b : Span m l z y) : Span n l s y := by
  have h := a.le
  have k := b.le
  refine ⟨by omega,?_,fun i hi hj => ?_⟩
  · rw [show l-n = l-m+(m-n) by omega,Function.iterate_add_apply,a.eq,b.eq]
  · by_cases hm : i ≤ m
    · exact a.safe i hi hm
    · rw [show i-n = i-m+(m-n) by omega,Function.iterate_add_apply,a.eq]
      exact b.safe i (by omega) hj


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk : Span 4000 3459964 (.st 3523 6385 4332 6385 6384 6347 3523 567 17) (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) := by
  exact (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 4000 4032 (k:=5) (s:=(.st 3523 6385 4332 6385 6384 6347 3523 567 17)) (z:=(.st 6433 4377 4377 6430 6433 6369 3536 572 17)) (by decide +kernel) rfl rfl)
    (leaf 4032 4064 (k:=5) (s:=(.st 6433 4377 4377 6430 6433 6369 3536 572 17)) (z:=(.st 6485 4407 4407 6485 6489 6413 3562 576 18)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4064 4096 (k:=5) (s:=(.st 6485 4407 4407 6485 6489 6413 3562 576 18)) (z:=(.st 6535 4446 4446 6535 6531 6457 3601 581 18)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4096 4128 (k:=5) (s:=(.st 6535 4446 4446 6535 6531 6457 3601 581 18)) (z:=(.st 6587 4479 4479 6585 6587 6523 3601 586 18)) (by decide +kernel) rfl rfl)
    (leaf 4128 4160 (k:=5) (s:=(.st 6587 4479 4479 6585 6587 6523 3601 586 18)) (z:=(.st 6635 4512 4512 6635 6629 6567 3653 591 18)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4160 4224 (k:=6) (s:=(.st 6635 4512 4512 6635 6629 6567 3653 591 18)) (z:=(.st 4593 6730 4593 6730 6727 6677 3679 602 18)) (by decide +kernel) rfl rfl)
    (leaf 4224 4288 (k:=6) (s:=(.st 4593 6730 4593 6730 6727 6677 3679 602 18)) (z:=(.st 6839 2 4659 6830 6839 6809 3679 610 18)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4288 4352 (k:=6) (s:=(.st 6839 2 4659 6830 6839 6809 3679 610 18)) (z:=(.st 6935 6944 4728 6935 6944 6908 3757 619 19)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4352 4416 (k:=6) (s:=(.st 6935 6944 4728 6935 6944 6908 3757 619 19)) (z:=(.st 7035 7040 4794 7035 7028 7040 3796 629 19)) (by decide +kernel) rfl rfl)
    (leaf 4416 4480 (k:=6) (s:=(.st 7035 7040 4794 7035 7028 7040 3796 629 19)) (z:=(.st 2 7135 4863 7135 7133 7117 3848 639 20)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 4480 4544 (k:=6) (s:=(.st 2 7135 4863 7135 7133 7117 3848 639 20)) (z:=(.st 4941 7230 4941 7230 7224 7227 3887 649 20)) (by decide +kernel) rfl rfl)
    (leaf 4544 4608 (k:=6) (s:=(.st 4941 7230 4941 7230 7224 7227 3887 649 20)) (z:=(.st 7325 5013 5013 7325 7336 7337 3952 657 20)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4608 4672 (k:=6) (s:=(.st 7325 5013 5013 7325 7336 7337 3952 657 20)) (z:=(.st 7434 7430 5079 7430 7434 7414 4043 668 20)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4672 4736 (k:=6) (s:=(.st 7434 7430 5079 7430 7434 7414 4043 668 20)) (z:=(.st 7535 5142 5142 7530 7532 7535 4082 677 20)) (by decide +kernel) rfl rfl)
    (leaf 4736 4800 (k:=6) (s:=(.st 7535 5142 5142 7530 7532 7535 4082 677 20)) (z:=(.st 7630 7612 5223 7630 7623 7612 4199 688 20)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4800 4864 (k:=6) (s:=(.st 7630 7612 5223 7630 7623 7612 4199 688 20)) (z:=(.st 2 5298 5298 7730 7735 7711 4238 696 20)) (by decide +kernel) rfl rfl)
    (leaf 4864 4928 (k:=6) (s:=(.st 2 5298 5298 7730 7735 7711 4238 696 20)) (z:=(.st 4342 7845 5358 7845 7840 7788 4342 704 20)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4928 4992 (k:=6) (s:=(.st 4342 7845 5358 7845 7840 7788 4342 704 20)) (z:=(.st 7887 7940 5433 7940 7938 7887 4381 714 21)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4992 5000 (k:=3) (s:=(.st 7887 7940 5433 7940 7938 7887 4381 714 21)) (z:=(.st 5442 7955 5442 7955 7952 7909 4381 714 21)) (by decide +kernel) rfl rfl)
    (leaf 5000 5064 (k:=6) (s:=(.st 5442 7955 5442 7955 7952 7909 4381 714 21)) (z:=(.st 4472 8055 5508 8055 8043 8019 4472 724 22)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 5064 5128 (k:=6) (s:=(.st 4472 8055 5508 8055 8043 8019 4472 724 22)) (z:=(.st 8155 4511 5571 8155 8148 8118 4511 732 23)) (by decide +kernel) rfl rfl)
    (leaf 5128 5192 (k:=6) (s:=(.st 8155 4511 5571 8155 8148 8118 4511 732 23)) (z:=(.st 5652 8253 5652 8245 8253 8206 4589 742 24)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5192 5256 (k:=6) (s:=(.st 5652 8253 5652 8245 8253 8206 4589 742 24)) (z:=(.st 8345 2 5721 8345 8344 8294 4693 752 24)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5256 5320 (k:=6) (s:=(.st 8345 2 5721 8345 8344 8294 4693 752 24)) (z:=(.st 8442 8448 5787 8440 8442 8448 4706 761 24)) (by decide +kernel) rfl rfl)
    (leaf 5320 5384 (k:=6) (s:=(.st 8442 8448 5787 8440 8442 8448 4706 761 24)) (z:=(.st 5868 8536 5868 8535 8540 8536 4784 771 24)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 5384 5448 (k:=6) (s:=(.st 5868 8536 5868 8535 8540 8536 4784 771 24)) (z:=(.st 5937 2 5937 8635 8631 8613 4901 781 25)) (by decide +kernel) rfl rfl)
    (leaf 5448 5512 (k:=6) (s:=(.st 5937 2 5937 8635 8631 8613 4901 781 25)) (z:=(.st 5997 8740 5997 8740 8736 8734 4979 788 26)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5512 5576 (k:=6) (s:=(.st 5997 8740 5997 8740 8736 8734 4979 788 26)) (z:=(.st 8840 8833 6078 8840 8841 8833 5044 796 27)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5576 5640 (k:=6) (s:=(.st 8840 8833 6078 8840 8841 8833 5044 796 27)) (z:=(.st 8939 8921 6141 8940 8939 8921 5122 806 27)) (by decide +kernel) rfl rfl)
    (leaf 5640 5704 (k:=6) (s:=(.st 8939 8921 6141 8940 8939 8921 5122 806 27)) (z:=(.st 9040 9051 6201 9040 9051 9031 5161 816 28)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 5704 5768 (k:=6) (s:=(.st 9040 9051 6201 9040 9051 9031 5161 816 28)) (z:=(.st 9142 9145 6273 9145 9142 9141 5174 826 28)) (by decide +kernel) rfl rfl)
    (leaf 5768 5832 (k:=6) (s:=(.st 9142 9145 6273 9145 9142 9141 5174 826 28)) (z:=(.st 6348 9254 6348 9250 9254 9218 5213 834 29)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5832 5896 (k:=6) (s:=(.st 6348 9254 6348 9250 9254 9218 5213 834 29)) (z:=(.st 6414 9359 6414 9355 9359 9339 5213 843 29)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5896 5960 (k:=6) (s:=(.st 6414 9359 6414 9355 9359 9339 5213 843 29)) (z:=(.st 9460 9464 6474 9460 9464 9427 5317 853 29)) (by decide +kernel) rfl rfl)
    (leaf 5960 6024 (k:=6) (s:=(.st 9460 9464 6474 9460 9464 9427 5317 853 29)) (z:=(.st 2 6543 6543 9565 9562 9526 5356 862 31)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6024 6088 (k:=6) (s:=(.st 2 6543 6543 9565 9562 9526 5356 862 31)) (z:=(.st 9665 2 6609 9665 9667 9614 5447 872 31)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6088 6152 (k:=6) (s:=(.st 9665 2 6609 9665 9667 9614 5447 872 31)) (z:=(.st 9779 2 6684 9755 9779 9713 5512 880 31)) (by decide +kernel) rfl rfl)
    (leaf 6152 6216 (k:=6) (s:=(.st 9779 2 6684 9755 9779 9713 5512 880 31)) (z:=(.st 2 9891 6747 9855 9891 9823 5603 888 31)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6216 6280 (k:=6) (s:=(.st 2 9891 6747 9855 9891 9823 5603 888 31)) (z:=(.st 2 6822 6822 9955 9975 9944 5668 898 31)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6280 6344 (k:=6) (s:=(.st 2 6822 6822 9955 9975 9944 5668 898 31)) (z:=(.st 10073 10065 6894 10065 10073 10032 5668 908 32)) (by decide +kernel) rfl rfl)
    (leaf 6344 6408 (k:=6) (s:=(.st 10073 10065 6894 10065 10073 10032 5668 908 32)) (z:=(.st 2 10153 6954 10165 10185 10153 5707 916 32)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 6408 6472 (k:=6) (s:=(.st 2 10153 6954 10165 10185 10153 5707 916 32)) (z:=(.st 7032 10275 7032 10275 10283 10263 5759 924 32)) (by decide +kernel) rfl rfl)
    (leaf 6472 6536 (k:=6) (s:=(.st 7032 10275 7032 10275 10283 10263 5759 924 32)) (z:=(.st 7101 2 7101 10370 10381 10362 5902 933 33)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6536 6600 (k:=6) (s:=(.st 7101 2 7101 10370 10381 10362 5902 933 33)) (z:=(.st 2 7173 7173 10470 10479 10439 5941 942 34)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6600 6664 (k:=6) (s:=(.st 2 7173 7173 10470 10479 10439 5941 942 34)) (z:=(.st 10575 2 7248 10575 10570 10527 6019 952 34)) (by decide +kernel) rfl rfl)
    (leaf 6664 6728 (k:=6) (s:=(.st 10575 2 7248 10575 10570 10527 6019 952 34)) (z:=(.st 10661 2 7332 10665 10661 10637 6032 962 35)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6728 6792 (k:=6) (s:=(.st 10661 2 7332 10665 10661 10637 6032 962 35)) (z:=(.st 10765 7401 7401 10765 10766 10714 6136 971 35)) (by decide +kernel) rfl rfl)
    (leaf 6792 6856 (k:=6) (s:=(.st 10765 7401 7401 10765 10766 10714 6136 971 35)) (z:=(.st 10865 10864 7464 10865 10864 10813 6227 981 35)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6856 6920 (k:=6) (s:=(.st 10865 10864 7464 10865 10864 10813 6227 981 35)) (z:=(.st 10970 10976 7536 10970 10976 10901 6253 990 36)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6920 6984 (k:=6) (s:=(.st 10970 10976 7536 10970 10976 10901 6253 990 36)) (z:=(.st 7599 11081 7599 11080 11081 10989 6344 997 36)) (by decide +kernel) rfl rfl)
    (leaf 6984 7048 (k:=6) (s:=(.st 7599 11081 7599 11080 11081 10989 6344 997 36)) (z:=(.st 7671 2 7671 11175 11179 11099 6422 1007 36)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 7048 7112 (k:=6) (s:=(.st 7671 2 7671 11175 11179 11099 6422 1007 36)) (z:=(.st 7746 11277 7746 11275 11277 11198 6448 1016 37)) (by decide +kernel) rfl rfl)
    (leaf 7112 7176 (k:=6) (s:=(.st 7746 11277 7746 11275 11277 11198 6448 1016 37)) (z:=(.st 11382 11308 7806 11380 11382 11308 6487 1026 37)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7176 7240 (k:=6) (s:=(.st 11382 11308 7806 11380 11382 11308 6487 1026 37)) (z:=(.st 11485 2 7869 11485 11480 11418 6539 1037 37)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7240 7304 (k:=6) (s:=(.st 11485 2 7869 11485 11480 11418 6539 1037 37)) (z:=(.st 7944 11585 7944 11585 11578 11528 6604 1044 38)) (by decide +kernel) rfl rfl)
    (leaf 7304 7368 (k:=6) (s:=(.st 7944 11585 7944 11585 11578 11528 6604 1044 38)) (z:=(.st 8013 11638 8013 11680 11690 11638 6617 1054 38)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 7368 7432 (k:=6) (s:=(.st 8013 11638 8013 11680 11690 11638 6617 1054 38)) (z:=(.st 11795 8082 8082 11780 11795 11726 6773 1063 39)) (by decide +kernel) rfl rfl)
    (leaf 7432 7496 (k:=6) (s:=(.st 11795 8082 8082 11780 11795 11726 6773 1063 39)) (z:=(.st 8154 11885 8154 11885 11893 11836 6812 1072 39)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7496 7560 (k:=6) (s:=(.st 8154 11885 8154 11885 11893 11836 6812 1072 39)) (z:=(.st 8223 11985 8223 11985 11991 11957 6838 1082 39)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7560 7624 (k:=6) (s:=(.st 8223 11985 8223 11985 11991 11957 6838 1082 39)) (z:=(.st 8298 12090 8298 12090 12096 12023 6838 1092 40)) (by decide +kernel) rfl rfl)
    (leaf 7624 7688 (k:=6) (s:=(.st 8298 12090 8298 12090 12096 12023 6838 1092 40)) (z:=(.st 8373 2 8373 12185 12180 12122 6929 1103 40)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 7688 7752 (k:=6) (s:=(.st 8373 2 8373 12185 12180 12122 6929 1103 40)) (z:=(.st 8439 12280 8439 12280 12278 12199 7033 1113 40)) (by decide +kernel) rfl rfl)
    (leaf 7752 7816 (k:=6) (s:=(.st 8439 12280 8439 12280 12278 12199 7033 1113 40)) (z:=(.st 12298 8523 8523 12375 12390 12298 7111 1120 40)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7816 7880 (k:=6) (s:=(.st 12298 8523 8523 12375 12390 12298 7111 1120 40)) (z:=(.st 12419 8586 8586 12480 12502 12419 7163 1126 40)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7880 7944 (k:=6) (s:=(.st 12419 8586 8586 12480 12502 12419 7163 1126 40)) (z:=(.st 12614 12562 8658 12585 12614 12562 7228 1132 40)) (by decide +kernel) rfl rfl)
    (leaf 7944 8008 (k:=6) (s:=(.st 12614 12562 8658 12585 12614 12562 7228 1132 40)) (z:=(.st 12685 2 8727 12685 12712 12661 7267 1142 40)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8008 8072 (k:=6) (s:=(.st 12685 2 8727 12685 12712 12661 7267 1142 40)) (z:=(.st 2 8796 8796 12785 12810 12771 7319 1150 40)) (by decide +kernel) rfl rfl)
    (leaf 8072 8136 (k:=6) (s:=(.st 2 8796 8796 12785 12810 12771 7319 1150 40)) (z:=(.st 8868 12890 8868 12890 12922 12881 7358 1158 41)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8136 8200 (k:=6) (s:=(.st 8868 12890 8868 12890 12922 12881 7358 1158 41)) (z:=(.st 2 8934 8934 12995 13020 12991 7397 1166 41)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8200 8264 (k:=6) (s:=(.st 2 8934 8934 12995 13020 12991 7397 1166 41)) (z:=(.st 2 9006 9006 13105 13118 13079 7423 1176 41)) (by decide +kernel) rfl rfl)
    (leaf 8264 8328 (k:=6) (s:=(.st 2 9006 9006 13105 13118 13079 7423 1176 41)) (z:=(.st 9078 13215 9078 13215 13223 13178 7501 1184 41)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 8328 8456 (k:=7) (s:=(.st 9078 13215 9078 13215 13223 13178 7501 1184 41)) (z:=(.st 13420 9231 9231 13420 13419 13387 7631 1201 41)) (by decide +kernel) rfl rfl)
    (leaf 8456 8584 (k:=7) (s:=(.st 13420 9231 9231 13420 13419 13387 7631 1201 41)) (z:=(.st 9381 13610 9381 13610 13615 13596 7748 1220 41)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8584 8712 (k:=7) (s:=(.st 9381 13610 9381 13610 13615 13596 7748 1220 41)) (z:=(.st 2 13830 9516 13830 13825 13827 7774 1237 42)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8712 8840 (k:=7) (s:=(.st 2 13830 9516 13830 13825 13827 7774 1237 42)) (z:=(.st 14030 9651 9651 14030 14035 14047 7787 1255 44)) (by decide +kernel) rfl rfl)
    (leaf 8840 8968 (k:=7) (s:=(.st 14030 9651 9651 14030 14035 14047 7787 1255 44)) (z:=(.st 14240 9783 9783 14240 14238 14212 7904 1274 45)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8968 9096 (k:=7) (s:=(.st 14240 9783 9783 14240 14238 14212 7904 1274 45)) (z:=(.st 14448 14432 9924 14440 14448 14432 8021 1291 45)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9096 9224 (k:=7) (s:=(.st 14448 14432 9924 14440 14448 14432 8021 1291 45)) (z:=(.st 10068 14650 10068 14650 14651 14641 8138 1308 46)) (by decide +kernel) rfl rfl)
    (leaf 9224 9352 (k:=7) (s:=(.st 10068 14650 10068 14650 14651 14641 8138 1308 46)) (z:=(.st 14855 10212 10212 14855 14847 14828 8242 1325 46)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 9352 9480 (k:=7) (s:=(.st 14855 10212 10212 14855 14847 14828 8242 1325 46)) (z:=(.st 10344 15065 10344 15065 15064 15059 8359 1341 47)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9480 9608 (k:=7) (s:=(.st 10344 15065 10344 15065 15064 15059 8359 1341 47)) (z:=(.st 15270 15267 10491 15270 15267 15257 8489 1360 47)) (by decide +kernel) rfl rfl)
    (leaf 9608 9736 (k:=7) (s:=(.st 15270 15267 10491 15270 15267 15257 8489 1360 47)) (z:=(.st 15465 15477 10632 15465 15477 15433 8593 1379 47)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 9736 9864 (k:=7) (s:=(.st 15465 15477 10632 15465 15477 15433 8593 1379 47)) (z:=(.st 10776 15685 10776 15685 15680 15609 8762 1395 47)) (by decide +kernel) rfl rfl)
    (leaf 9864 9992 (k:=7) (s:=(.st 10776 15685 10776 15685 15680 15609 8762 1395 47)) (z:=(.st 15875 15904 10908 15875 15904 15829 8879 1413 47)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9992 10000 (k:=3) (s:=(.st 15875 15904 10908 15875 15904 15829 8879 1413 47)) (z:=(.st 15851 15895 10914 15895 15918 15851 8879 1413 47)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10000 10128 (k:=7) (s:=(.st 15851 15895 10914 15895 15918 15851 8879 1413 47)) (z:=(.st 16104 16105 11058 16105 16114 16104 9022 1428 47)) (by decide +kernel) rfl rfl)
    (leaf 10128 10256 (k:=7) (s:=(.st 16104 16105 11058 16105 16114 16104 9022 1428 47)) (z:=(.st 11199 2 11199 16300 16310 16313 9113 1447 48)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 10256 10384 (k:=7) (s:=(.st 11199 2 11199 16300 16310 16313 9113 1447 48)) (z:=(.st 16510 11331 11331 16510 16520 16489 9269 1465 49)) (by decide +kernel) rfl rfl)
    (leaf 10384 10512 (k:=7) (s:=(.st 16510 11331 11331 16510 16520 16489 9269 1465 49)) (z:=(.st 16716 16698 11463 16710 16716 16698 9347 1486 49)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10512 10640 (k:=7) (s:=(.st 16716 16698 11463 16710 16716 16698 9347 1486 49)) (z:=(.st 16929 2 11598 16920 16933 16929 9451 1502 50)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10640 10768 (k:=7) (s:=(.st 16929 2 11598 16920 16933 16929 9451 1502 50)) (z:=(.st 2 11751 11751 17115 17108 17083 9659 1524 50)) (by decide +kernel) rfl rfl)
    (leaf 10768 10896 (k:=7) (s:=(.st 2 11751 11751 17115 17108 17083 9659 1524 50)) (z:=(.st 11892 17325 11892 17315 17325 17281 9763 1542 51)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 10896 11024 (k:=7) (s:=(.st 11892 17325 11892 17315 17325 17281 9763 1542 51)) (z:=(.st 12039 17520 12039 17520 17521 17424 9854 1562 52)) (by decide +kernel) rfl rfl)
    (leaf 11024 11152 (k:=7) (s:=(.st 12039 17520 12039 17520 17521 17424 9854 1562 52)) (z:=(.st 17717 2 12186 17715 17717 17666 9958 1580 54)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 11152 11280 (k:=7) (s:=(.st 17717 2 12186 17715 17717 17666 9958 1580 54)) (z:=(.st 12321 17925 12321 17925 17920 17886 10049 1596 54)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11280 11408 (k:=7) (s:=(.st 12321 17925 12321 17925 17920 17886 10049 1596 54)) (z:=(.st 10166 18125 12468 18125 18130 18051 10166 1613 56)) (by decide +kernel) rfl rfl)
    (leaf 11408 11536 (k:=7) (s:=(.st 10166 18125 12468 18125 18130 18051 10166 1613 56)) (z:=(.st 18330 18333 12603 18330 18333 18227 10309 1632 57)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 11536 11664 (k:=7) (s:=(.st 18330 18333 12603 18330 18333 18227 10309 1632 57)) (z:=(.st 18536 12741 12741 18530 18536 18469 10322 1651 59)) (by decide +kernel) rfl rfl)
    (leaf 11664 11792 (k:=7) (s:=(.st 18536 12741 12741 18530 18536 18469 10322 1651 59)) (z:=(.st 12882 18730 12882 18730 18718 18678 10504 1670 59)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 11792 11920 (k:=7) (s:=(.st 12882 18730 12882 18730 18718 18678 10504 1670 59)) (z:=(.st 18921 18915 13026 18915 18921 18876 10634 1691 60)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11920 12048 (k:=7) (s:=(.st 18921 18915 13026 18915 18921 18876 10634 1691 60)) (z:=(.st 1 19115 13173 19115 19103 19074 10751 1710 61)) (by decide +kernel) rfl rfl)
    (leaf 12048 12176 (k:=7) (s:=(.st 1 19115 13173 19115 19103 19074 10751 1710 61)) (z:=(.st 19320 19294 13308 19320 19313 19294 10907 1727 61)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 12176 12304 (k:=7) (s:=(.st 19320 19294 13308 19320 19313 19294 10907 1727 61)) (z:=(.st 19510 13446 13446 19510 19509 19503 11024 1748 62)) (by decide +kernel) rfl rfl)
    (leaf 12304 12432 (k:=7) (s:=(.st 19510 13446 13446 19510 19509 19503 11024 1748 62)) (z:=(.st 19715 13584 13584 19715 19719 19701 11128 1766 62)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 12432 12560 (k:=7) (s:=(.st 19715 13584 13584 19715 19719 19701 11128 1766 62)) (z:=(.st 19910 19922 13737 19910 19922 19877 11219 1786 62)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 12560 12688 (k:=7) (s:=(.st 19910 19922 13737 19910 19922 19877 11219 1786 62)) (z:=(.st 13884 20120 13884 20120 20111 20053 11323 1805 63)) (by decide +kernel) rfl rfl)
    (leaf 12688 12816 (k:=7) (s:=(.st 13884 20120 13884 20120 20111 20053 11323 1805 63)) (z:=(.st 14022 20321 14022 20315 20321 20273 11479 1823 63)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 12816 12944 (k:=7) (s:=(.st 14022 20321 14022 20315 20321 20273 11479 1823 63)) (z:=(.st 20530 14166 14166 20530 20524 20449 11596 1839 64)) (by decide +kernel) rfl rfl)
    (leaf 12944 13072 (k:=7) (s:=(.st 20530 14166 14166 20530 20524 20449 11596 1839 64)) (z:=(.st 20734 20724 14292 20730 20734 20724 11609 1858 65)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 13072 13200 (k:=7) (s:=(.st 20734 20724 14292 20730 20734 20724 11609 1858 65)) (z:=(.st 20933 2 14424 20920 20937 20933 11713 1878 66)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 13200 13328 (k:=7) (s:=(.st 20933 2 14424 20920 20937 20933 11713 1878 66)) (z:=(.st 14577 21130 14577 21130 21133 21087 11882 1896 66)) (by decide +kernel) rfl rfl)
    (leaf 13328 13456 (k:=7) (s:=(.st 14577 21130 14577 21130 21133 21087 11882 1896 66)) (z:=(.st 2 14727 14727 21325 21329 21307 11947 1915 67)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 13456 13584 (k:=7) (s:=(.st 2 14727 14727 21325 21329 21307 11947 1915 67)) (z:=(.st 21532 14862 14862 21530 21532 21527 11999 1934 68)) (by decide +kernel) rfl rfl)
    (leaf 13584 13712 (k:=7) (s:=(.st 21532 14862 14862 21530 21532 21527 11999 1934 68)) (z:=(.st 15009 2 15009 21730 21735 21736 12116 1951 69)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 13712 13840 (k:=7) (s:=(.st 15009 2 15009 21730 21735 21736 12116 1951 69)) (z:=(.st 15153 21940 15153 21940 21938 21945 12233 1967 70)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 13840 13968 (k:=7) (s:=(.st 15153 21940 15153 21940 21938 21945 12233 1967 70)) (z:=(.st 22132 15294 15294 22140 22148 22132 12311 1986 71)) (by decide +kernel) rfl rfl)
    (leaf 13968 14096 (k:=7) (s:=(.st 22132 15294 15294 22140 22148 22132 12311 1986 71)) (z:=(.st 22345 2 15429 22345 22358 22319 12493 2004 71)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 14096 14224 (k:=7) (s:=(.st 22345 2 15429 22345 22358 22319 12493 2004 71)) (z:=(.st 2 22555 15573 22555 22554 22528 12571 2021 71)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 14224 14352 (k:=7) (s:=(.st 2 22555 15573 22555 22554 22528 12571 2021 71)) (z:=(.st 15711 22760 15711 22760 22757 22737 12701 2039 72)) (by decide +kernel) rfl rfl)
    (leaf 14352 14480 (k:=7) (s:=(.st 15711 22760 15711 22760 22757 22737 12701 2039 72)) (z:=(.st 15849 22968 15849 22955 22960 22968 12844 2057 72)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 14480 14608 (k:=7) (s:=(.st 15849 22968 15849 22955 22960 22968 12844 2057 72)) (z:=(.st 2 15984 15984 23160 23177 23133 12961 2075 73)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 14608 14736 (k:=7) (s:=(.st 2 15984 15984 23160 23177 23133 12961 2075 73)) (z:=(.st 16131 23380 16131 23360 23380 23309 13091 2093 74)) (by decide +kernel) rfl rfl)
    (leaf 14736 14864 (k:=7) (s:=(.st 16131 23380 16131 23360 23380 23309 13091 2093 74)) (z:=(.st 2 16272 16272 23550 23569 23551 13208 2114 74)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 14864 14992 (k:=7) (s:=(.st 2 16272 16272 23550 23569 23551 13208 2114 74)) (z:=(.st 13312 16413 16413 23755 23779 23760 13312 2130 74)) (by decide +kernel) rfl rfl)
    (leaf 14992 15120 (k:=7) (s:=(.st 13312 16413 16413 23755 23779 23760 13312 2130 74)) (z:=(.st 23980 16554 16554 23970 23989 23980 13403 2145 74)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 15120 15248 (k:=7) (s:=(.st 23980 16554 16554 23970 23989 23980 13403 2145 74)) (z:=(.st 24180 24199 16686 24180 24199 24167 13507 2164 75)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 15248 15376 (k:=7) (s:=(.st 24180 24199 16686 24180 24199 24167 13507 2164 75)) (z:=(.st 13637 2 16824 24390 24402 24409 13637 2178 76)) (by decide +kernel) rfl rfl)
    (leaf 15376 15504 (k:=7) (s:=(.st 13637 2 16824 24390 24402 24409 13637 2178 76)) (z:=(.st 16971 24610 16971 24610 24605 24596 13754 2194 78)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 15504 15632 (k:=7) (s:=(.st 16971 24610 16971 24610 24605 24596 13754 2194 78)) (z:=(.st 24783 24815 17097 24815 24808 24783 13988 2209 79)) (by decide +kernel) rfl rfl)
    (leaf 15632 15760 (k:=7) (s:=(.st 24783 24815 17097 24815 24808 24783 13988 2209 79)) (z:=(.st 17244 25010 17244 25010 25004 24992 14131 2228 79)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 15760 15888 (k:=7) (s:=(.st 17244 25010 17244 25010 25004 24992 14131 2228 79)) (z:=(.st 25207 2 17382 25205 25207 25201 14183 2249 80)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 15888 16016 (k:=7) (s:=(.st 25207 2 17382 25205 25207 25201 14183 2249 80)) (z:=(.st 25415 17526 17526 25415 25417 25377 14222 2269 81)) (by decide +kernel) rfl rfl)
    (leaf 16016 16144 (k:=7) (s:=(.st 25415 17526 17526 25415 25417 25377 14222 2269 81)) (z:=(.st 25625 25627 17658 25625 25627 25586 14326 2285 82)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 16144 16272 (k:=7) (s:=(.st 25625 25627 17658 25625 25627 25586 14326 2285 82)) (z:=(.st 25825 25830 17796 25825 25830 25784 14456 2303 83)) (by decide +kernel) rfl rfl)
    (leaf 16272 16400 (k:=7) (s:=(.st 25825 25830 17796 25825 25830 25784 14456 2303 83)) (z:=(.st 26025 26047 17928 26025 26047 26004 14534 2320 85)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 16400 16528 (k:=7) (s:=(.st 26025 26047 17928 26025 26047 26004 14534 2320 85)) (z:=(.st 26243 26235 18066 26235 26243 26213 14638 2337 85)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 16528 16656 (k:=7) (s:=(.st 26243 26235 18066 26235 26243 26213 14638 2337 85)) (z:=(.st 26460 26466 18198 26440 26460 26466 14794 2351 86)) (by decide +kernel) rfl rfl)
    (leaf 16656 16912 (k:=8) (s:=(.st 26460 26466 18198 26440 26460 26466 14794 2351 86)) (z:=(.st 26865 26873 18471 26865 26866 26873 15041 2387 86)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 16912 17168 (k:=8) (s:=(.st 26865 26873 18471 26865 26866 26873 15041 2387 86)) (z:=(.st 2 18747 18747 27275 27286 27214 15353 2423 89)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 17168 17424 (k:=8) (s:=(.st 2 18747 18747 27275 27286 27214 15353 2423 89)) (z:=(.st 2 27685 19023 27675 27685 27621 15548 2461 91)) (by decide +kernel) rfl rfl)
    (leaf 17424 17680 (k:=8) (s:=(.st 2 27685 19023 27675 27685 27621 15548 2461 91)) (z:=(.st 28090 28091 19302 28090 28091 28039 15782 2495 94)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 17680 17936 (k:=8) (s:=(.st 28090 28091 19302 28090 28091 28039 15782 2495 94)) (z:=(.st 28504 28479 19578 28500 28504 28479 16003 2528 94)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 17936 18192 (k:=8) (s:=(.st 28504 28479 19578 28500 28504 28479 16003 2528 94)) (z:=(.st 19854 28917 19854 28900 28917 28886 16367 2561 95)) (by decide +kernel) rfl rfl)
    (leaf 18192 18448 (k:=8) (s:=(.st 19854 28917 19854 28900 28917 28886 16367 2561 95)) (z:=(.st 20136 29309 20136 29305 29309 29282 16523 2599 99)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 18448 18704 (k:=8) (s:=(.st 20136 29309 20136 29305 29309 29282 16523 2599 99)) (z:=(.st 29708 20421 20421 29705 29708 29612 16861 2635 103)) (by decide +kernel) rfl rfl)
    (leaf 18704 18960 (k:=8) (s:=(.st 29708 20421 20421 29705 29708 29612 16861 2635 103)) (z:=(.st 30121 2 20688 30105 30121 30052 16978 2673 106)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 18960 19216 (k:=8) (s:=(.st 30121 2 20688 30105 30121 30052 16978 2673 106)) (z:=(.st 30510 30527 20976 30510 30527 30448 17212 2709 106)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 19216 19472 (k:=8) (s:=(.st 30510 30527 20976 30510 30527 30448 17212 2709 106)) (z:=(.st 2 21261 21261 30915 30912 30899 17498 2745 107)) (by decide +kernel) rfl rfl)
    (leaf 19472 19728 (k:=8) (s:=(.st 2 21261 21261 30915 30912 30899 17498 2745 107)) (z:=(.st 31310 31273 21537 31310 31311 31273 17771 2784 108)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 19728 19984 (k:=8) (s:=(.st 31310 31273 21537 31310 31311 31273 17771 2784 108)) (z:=(.st 31731 31658 21828 31720 31731 31658 18083 2817 108)) (by decide +kernel) rfl rfl)
    (leaf 19984 20000 (k:=4) (s:=(.st 31731 31658 21828 31720 31731 31658 18083 2817 108)) (z:=(.st 31740 31752 21843 31740 31752 31691 18083 2820 108)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 20000 20256 (k:=8) (s:=(.st 31740 31752 21843 31740 31752 31691 18083 2820 108)) (z:=(.st 2 22128 22128 32155 32165 32131 18317 2853 109)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 20256 20512 (k:=8) (s:=(.st 2 22128 22128 32155 32165 32131 18317 2853 109)) (z:=(.st 32570 18499 22413 32570 32571 32483 18499 2891 111)) (by decide +kernel) rfl rfl)
    (leaf 20512 20768 (k:=8) (s:=(.st 32570 18499 22413 32570 32571 32483 18499 2891 111)) (z:=(.st 22686 32975 22686 32975 32963 32901 18577 2929 116)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 20768 21024 (k:=8) (s:=(.st 22686 32975 22686 32975 32963 32901 18577 2929 116)) (z:=(.st 33370 22959 22959 33370 33376 33253 18824 2969 118)) (by decide +kernel) rfl rfl)
    (leaf 21024 21280 (k:=8) (s:=(.st 33370 22959 22959 33370 33376 33253 18824 2969 118)) (z:=(.st 33782 33638 23244 33780 33782 33638 19084 3006 119)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 21280 21536 (k:=8) (s:=(.st 33782 33638 23244 33780 33782 33638 19084 3006 119)) (z:=(.st 34181 23538 23538 34180 34181 34001 19318 3045 120)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 21536 21792 (k:=8) (s:=(.st 34181 23538 23538 34180 34181 34001 19318 3045 120)) (z:=(.st 34573 34575 23808 34575 34573 34507 19604 3079 121)) (by decide +kernel) rfl rfl)
    (leaf 21792 22048 (k:=8) (s:=(.st 34573 34575 23808 34575 34573 34507 19604 3079 121)) (z:=(.st 34993 19799 24072 34980 34993 34947 19799 3115 122)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 22048 22304 (k:=8) (s:=(.st 34993 19799 24072 34980 34993 34947 19799 3115 122)) (z:=(.st 24366 20033 24366 35380 35420 35376 20033 3147 123)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 22304 22560 (k:=8) (s:=(.st 24366 20033 24366 35380 35420 35376 20033 3147 123)) (z:=(.st 35833 24639 24639 35800 35833 35783 20189 3182 124)) (by decide +kernel) rfl rfl)
    (leaf 22560 22816 (k:=8) (s:=(.st 35833 24639 24639 35800 35833 35783 20189 3182 124)) (z:=(.st 24921 2 24921 36210 36232 36179 20501 3217 125)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 22816 23072 (k:=8) (s:=(.st 24921 2 24921 36210 36232 36179 20501 3217 125)) (z:=(.st 36620 25203 25203 36620 36631 36597 20761 3252 126)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 23072 23328 (k:=8) (s:=(.st 36620 25203 25203 36620 36631 36597 20761 3252 126)) (z:=(.st 2 37020 25488 37020 37023 37004 20969 3289 129)) (by decide +kernel) rfl rfl)
    (leaf 23328 23584 (k:=8) (s:=(.st 2 37020 25488 37020 37023 37004 20969 3289 129)) (z:=(.st 37420 37422 25761 37420 37422 37411 21242 3327 131)) (by decide +kernel) rfl rfl)))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 23584 23840 (k:=8) (s:=(.st 37420 37422 25761 37420 37422 37411 21242 3327 131)) (z:=(.st 26043 2 26043 37820 37835 37796 21619 3362 131)) (by decide +kernel) rfl rfl)
    (leaf 23840 24096 (k:=8) (s:=(.st 26043 2 26043 37820 37835 37796 21619 3362 131)) (z:=(.st 38225 38227 26316 38225 38227 38203 21853 3402 133)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 24096 24352 (k:=8) (s:=(.st 38225 38227 26316 38225 38227 38203 21853 3402 133)) (z:=(.st 26583 2 26583 38625 38633 38588 22126 3440 134)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 24352 24608 (k:=8) (s:=(.st 26583 2 26583 38625 38633 38588 22126 3440 134)) (z:=(.st 39039 39035 26868 39035 39032 39039 22373 3474 134)) (by decide +kernel) rfl rfl)
    (leaf 24608 24864 (k:=8) (s:=(.st 39039 39035 26868 39035 39032 39039 22373 3474 134)) (z:=(.st 39452 39446 27123 39450 39452 39446 22633 3512 135)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 24864 25120 (k:=8) (s:=(.st 39452 39446 27123 39450 39452 39446 22633 3512 135)) (z:=(.st 39837 2 27414 39835 39837 39831 22789 3555 136)) (by decide +kernel) rfl rfl)
    (leaf 25120 25376 (k:=8) (s:=(.st 39837 2 27414 39835 39837 39831 22789 3555 136)) (z:=(.st 27708 40240 27708 40240 40236 40227 22984 3591 138)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 25376 25632 (k:=8) (s:=(.st 27708 40240 27708 40240 40236 40227 22984 3591 138)) (z:=(.st 2 27981 27981 40645 40656 40623 23153 3628 140)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 25632 25888 (k:=8) (s:=(.st 2 27981 27981 40645 40656 40623 23153 3628 140)) (z:=(.st 41041 1 28263 41040 41041 41019 23374 3668 142)) (by decide +kernel) rfl rfl)
    (leaf 25888 26144 (k:=8) (s:=(.st 41041 1 28263 41040 41041 41019 23374 3668 142)) (z:=(.st 2 41435 28551 41435 41440 41437 23699 3704 142)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 26144 26400 (k:=8) (s:=(.st 2 41435 28551 41435 41440 41437 23699 3704 142)) (z:=(.st 2 41855 28821 41855 41860 41833 23894 3739 145)) (by decide +kernel) rfl rfl)
    (leaf 26400 26656 (k:=8) (s:=(.st 2 41855 28821 41855 41860 41833 23894 3739 145)) (z:=(.st 42265 29109 29109 42265 42266 42163 24089 3778 146)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 26656 26912 (k:=8) (s:=(.st 42265 29109 29109 42265 42266 42163 24089 3778 146)) (z:=(.st 42672 42675 29394 42675 42672 42537 24362 3814 146)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 26912 27168 (k:=8) (s:=(.st 42672 42675 29394 42675 42672 42537 24362 3814 146)) (z:=(.st 42977 2 29679 43070 43071 42977 24674 3850 147)) (by decide +kernel) rfl rfl)
    (leaf 27168 27424 (k:=8) (s:=(.st 42977 2 29679 43070 43071 42977 24674 3850 147)) (z:=(.st 29952 43477 29952 43475 43477 43384 24947 3887 147)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 27424 27680 (k:=8) (s:=(.st 29952 43477 29952 43475 43477 43384 24947 3887 147)) (z:=(.st 43875 43890 30234 43875 43890 43857 25051 3924 148)) (by decide +kernel) rfl rfl)
    (leaf 27680 27936 (k:=8) (s:=(.st 43875 43890 30234 43875 43890 43857 25051 3924 148)) (z:=(.st 44296 44290 30516 44290 44296 44253 25259 3958 150)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 27936 28192 (k:=8) (s:=(.st 44296 44290 30516 44290 44296 44253 25259 3958 150)) (z:=(.st 2 44685 30813 44685 44681 44572 25519 3999 152)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 28192 28448 (k:=8) (s:=(.st 2 44685 30813 44685 44681 44572 25519 3999 152)) (z:=(.st 2 31092 31092 45070 45080 45001 25688 4040 154)) (by decide +kernel) rfl rfl)
    (leaf 28448 28704 (k:=8) (s:=(.st 2 31092 31092 45070 45080 45001 25688 4040 154)) (z:=(.st 45408 1 31368 45480 45500 45408 25961 4073 156)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 28704 28960 (k:=8) (s:=(.st 45408 1 31368 45480 45500 45408 25961 4073 156)) (z:=(.st 45899 45900 31644 45900 45899 45771 26182 4113 156)) (by decide +kernel) rfl rfl)
    (leaf 28960 29216 (k:=8) (s:=(.st 45899 45900 31644 45900 45899 45771 26182 4113 156)) (z:=(.st 31908 46312 31908 46310 46312 46233 26377 4148 157)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 29216 29472 (k:=8) (s:=(.st 31908 46312 31908 46310 46312 46233 26377 4148 157)) (z:=(.st 32178 46715 32178 46715 46711 46673 26702 4182 158)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 29472 29728 (k:=8) (s:=(.st 32178 46715 32178 46715 46711 46673 26702 4182 158)) (z:=(.st 47105 32469 32469 47105 47103 47091 27014 4218 159)) (by decide +kernel) rfl rfl)
    (leaf 29728 29984 (k:=8) (s:=(.st 47105 32469 32469 47105 47103 47091 27014 4218 159)) (z:=(.st 47523 47520 32742 47520 47523 47487 27196 4255 160)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 29984 30240 (k:=8) (s:=(.st 47523 47520 32742 47520 47523 47487 27196 4255 160)) (z:=(.st 47929 33018 33018 47930 47929 47927 27469 4290 160)) (by decide +kernel) rfl rfl)
    (leaf 30240 30496 (k:=8) (s:=(.st 47929 33018 33018 47930 47929 47927 27469 4290 160)) (z:=(.st 33294 48335 33294 48325 48335 48312 27703 4328 162)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 30496 30752 (k:=8) (s:=(.st 33294 48335 33294 48325 48335 48312 27703 4328 162)) (z:=(.st 48735 48734 33576 48735 48734 48697 27976 4364 165)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 30752 31008 (k:=8) (s:=(.st 48735 48734 33576 48735 48734 48697 27976 4364 165)) (z:=(.st 33846 49150 33846 49150 49140 49137 28132 4400 166)) (by decide +kernel) rfl rfl)
    (leaf 31008 31264 (k:=8) (s:=(.st 33846 49150 33846 49150 49140 49137 28132 4400 166)) (z:=(.st 34134 49567 34134 49555 49567 49533 28366 4432 168)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 31264 31520 (k:=8) (s:=(.st 34134 49567 34134 49555 49567 49533 28366 4432 168)) (z:=(.st 49980 49984 34416 49965 49980 49984 28613 4463 170)) (by decide +kernel) rfl rfl)
    (leaf 31520 31776 (k:=8) (s:=(.st 49980 49984 34416 49965 49980 49984 28613 4463 170)) (z:=(.st 50385 2 34701 50385 50386 50391 28717 4498 172)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 31776 32032 (k:=8) (s:=(.st 50385 2 34701 50385 50386 50391 28717 4498 172)) (z:=(.st 2 34977 34977 50805 50806 50809 28912 4532 172)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 32032 32288 (k:=8) (s:=(.st 2 34977 34977 50805 50806 50809 28912 4532 172)) (z:=(.st 29081 2 35268 51205 51198 51194 29081 4572 174)) (by decide +kernel) rfl rfl)
    (leaf 32288 32544 (k:=8) (s:=(.st 29081 2 35268 51205 51198 51194 29081 4572 174)) (z:=(.st 35547 51610 35547 51610 51611 51601 29341 4605 176)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 32544 32800 (k:=8) (s:=(.st 35547 51610 35547 51610 51611 51601 29341 4605 176)) (z:=(.st 52045 2 35832 52015 52045 52008 29497 4638 177)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 32800 33056 (k:=8) (s:=(.st 52045 2 35832 52015 52045 52008 29497 4638 177)) (z:=(.st 52435 2 36117 52435 52444 52426 29653 4674 178)) (by decide +kernel) rfl rfl)
    (leaf 33056 33312 (k:=8) (s:=(.st 52435 2 36117 52435 52444 52426 29653 4674 178)) (z:=(.st 52845 2 36387 52845 52850 52844 29978 4709 179)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 33312 33824 (k:=9) (s:=(.st 52845 2 36387 52845 52850 52844 29978 4709 179)) (z:=(.st 36951 2 36951 53660 53669 53647 30407 4783 182)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 33824 34336 (k:=9) (s:=(.st 36951 2 36951 53660 53669 53647 30407 4783 182)) (z:=(.st 54475 37533 37533 54475 54474 54472 30784 4855 183)) (by decide +kernel) rfl rfl)
    (leaf 34336 34848 (k:=9) (s:=(.st 54475 37533 37533 54475 54474 54472 30784 4855 183)) (z:=(.st 2 38103 38103 55275 55279 55264 31187 4927 188)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 34848 35360 (k:=9) (s:=(.st 2 38103 38103 55275 55279 55264 31187 4927 188)) (z:=(.st 2 56084 38646 56085 56084 56067 31616 5004 193)) (by decide +kernel) rfl rfl)
    (leaf 35360 35872 (k:=9) (s:=(.st 2 56084 38646 56085 56084 56067 31616 5004 193)) (z:=(.st 31993 56900 39198 56900 56910 56892 31993 5076 195)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 35872 36384 (k:=9) (s:=(.st 31993 56900 39198 56900 56910 56892 31993 5076 195)) (z:=(.st 57705 2 39747 57705 57722 57684 32422 5154 198)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 36384 36896 (k:=9) (s:=(.st 57705 2 39747 57705 57722 57684 32422 5154 198)) (z:=(.st 58535 2 40311 58535 58534 58509 32864 5224 200)) (by decide +kernel) rfl rfl)
    (leaf 36896 37408 (k:=9) (s:=(.st 58535 2 40311 58535 58534 58509 32864 5224 200)) (z:=(.st 59345 1 40872 59345 59346 59257 33449 5297 203)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 37408 37920 (k:=9) (s:=(.st 59345 1 40872 59345 59346 59257 33449 5297 203)) (z:=(.st 60165 2 41424 60155 60165 60071 33878 5369 206)) (by decide +kernel) rfl rfl)
    (leaf 37920 38432 (k:=9) (s:=(.st 60165 2 41424 60155 60165 60071 33878 5369 206)) (z:=(.st 61005 60929 41994 60960 61005 60929 34294 5435 210)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 38432 38944 (k:=9) (s:=(.st 61005 60929 41994 60960 61005 60929 34294 5435 210)) (z:=(.st 61785 61789 42573 61785 61789 61666 34736 5510 212)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 38944 39456 (k:=9) (s:=(.st 61785 61789 42573 61785 61789 61666 34736 5510 212)) (z:=(.st 62615 43122 43122 62570 62615 62568 35269 5578 216)) (by decide +kernel) rfl rfl)
    (leaf 39456 39968 (k:=9) (s:=(.st 62615 43122 43122 62570 62615 62568 35269 5578 216)) (z:=(.st 63327 63395 43689 63395 63392 63327 35867 5651 219)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 39968 40480 (k:=9) (s:=(.st 63327 63395 43689 63395 63392 63327 35867 5651 219)) (z:=(.st 64210 44256 44256 64210 64204 64196 36374 5721 219)) (by decide +kernel) rfl rfl)
    (leaf 40480 40992 (k:=9) (s:=(.st 64210 44256 44256 64210 64204 64196 36374 5721 219)) (z:=(.st 2 65035 44802 65035 65037 64977 36881 5791 222)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 40992 41504 (k:=9) (s:=(.st 2 65035 44802 65035 65037 64977 36881 5791 222)) (z:=(.st 65850 65849 45354 65850 65849 65813 37349 5863 224)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 41504 42016 (k:=9) (s:=(.st 65850 65849 45354 65850 65849 65813 37349 5863 224)) (z:=(.st 45897 2 45897 66660 66668 66594 37687 5940 229)) (by decide +kernel) rfl rfl)
    (leaf 42016 42528 (k:=9) (s:=(.st 45897 2 45897 66660 66668 66594 37687 5940 229)) (z:=(.st 46461 67465 46461 67465 67466 67452 38077 6014 232)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 42528 43040 (k:=9) (s:=(.st 46461 67465 46461 67465 67466 67452 38077 6014 232)) (z:=(.st 68233 47013 47013 68280 68278 68233 38636 6088 234)) (by decide +kernel) rfl rfl)
    (leaf 43040 43552 (k:=9) (s:=(.st 68233 47013 47013 68280 68278 68233 38636 6088 234)) (z:=(.st 69080 69104 47568 69080 69104 69058 39169 6159 236)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 43552 44064 (k:=9) (s:=(.st 69080 69104 47568 69080 69104 69058 39169 6159 236)) (z:=(.st 48123 69902 48123 69890 69902 69861 39598 6235 240)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 44064 44576 (k:=9) (s:=(.st 48123 69902 48123 69890 69902 69861 39598 6235 240)) (z:=(.st 70715 70721 48672 70715 70721 70631 40144 6309 241)) (by decide +kernel) rfl rfl)
    (leaf 44576 45088 (k:=9) (s:=(.st 70715 70721 48672 70715 70721 70631 40144 6309 241)) (z:=(.st 71547 2 49212 71535 71547 71467 40573 6380 244)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 45088 45600 (k:=9) (s:=(.st 71547 2 49212 71535 71547 71467 40573 6380 244)) (z:=(.st 2 49773 49773 72355 72373 72347 40937 6451 247)) (by decide +kernel) rfl rfl)
    (leaf 45600 46112 (k:=9) (s:=(.st 2 49773 49773 72355 72373 72347 40937 6451 247)) (z:=(.st 2 73180 50331 73180 73171 73161 41366 6524 248)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 46112 46624 (k:=9) (s:=(.st 2 73180 50331 73180 73171 73161 41366 6524 248)) (z:=(.st 50868 74011 50868 73985 74011 73942 41938 6593 254)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 46624 47136 (k:=9) (s:=(.st 50868 74011 50868 73985 74011 73942 41938 6593 254)) (z:=(.st 2 74810 51432 74810 74823 74778 42458 6662 255)) (by decide +kernel) rfl rfl)
    (leaf 47136 47648 (k:=9) (s:=(.st 2 74810 51432 74810 74823 74778 42458 6662 255)) (z:=(.st 51999 75642 51999 75640 75642 75603 42913 6728 256)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 47648 48160 (k:=9) (s:=(.st 51999 75642 51999 75640 75642 75603 42913 6728 256)) (z:=(.st 52566 76475 52566 76465 76475 76439 43303 6795 258)) (by decide +kernel) rfl rfl)
    (leaf 48160 48672 (k:=9) (s:=(.st 52566 76475 52566 76465 76475 76439 43303 6795 258)) (z:=(.st 77280 77242 53133 77280 77273 77242 43706 6868 263)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 48672 49184 (k:=9) (s:=(.st 77280 77242 53133 77280 77273 77242 43706 6868 263)) (z:=(.st 78080 78071 53679 78080 78071 78067 44252 6942 266)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 49184 49696 (k:=9) (s:=(.st 78080 78071 53679 78080 78071 78067 44252 6942 266)) (z:=(.st 78900 78904 54228 78900 78904 78859 44642 7018 268)) (by decide +kernel) rfl rfl)
    (leaf 49696 49952 (k:=8) (s:=(.st 78900 78904 54228 78900 78904 78859 44642 7018 268)) (z:=(.st 54519 79310 54519 79300 79310 79288 44837 7051 270)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 49952 49984 (k:=5) (s:=(.st 54519 79310 54519 79300 79310 79288 44837 7051 270)) (z:=(.st 79355 2 54546 79355 79359 79332 44876 7057 270)) (by decide +kernel) rfl rfl)
    (leaf 49984 50000 (k:=4) (s:=(.st 79355 2 54546 79355 79359 79332 44876 7057 270)) (z:=(.st 79375 2 54567 79375 79380 79343 44941 7060 270)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 50000 50512 (k:=9) (s:=(.st 79375 2 54567 79375 79380 79343 44941 7060 270)) (z:=(.st 2 80190 55119 80190 80185 80179 45344 7136 273)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 50512 51024 (k:=9) (s:=(.st 2 80190 55119 80190 80185 80179 45344 7136 273)) (z:=(.st 80980 80990 55686 80980 80990 80938 45929 7210 275)) (by decide +kernel) rfl rfl)
    (leaf 51024 51536 (k:=9) (s:=(.st 80980 80990 55686 80980 80990 80938 45929 7210 275)) (z:=(.st 81741 81785 56247 81785 81788 81741 46423 7285 278)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 51536 52048 (k:=9) (s:=(.st 81741 81785 56247 81785 81788 81741 46423 7285 278)) (z:=(.st 82590 82607 56802 82590 82607 82566 46969 7357 280)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 52048 52560 (k:=9) (s:=(.st 82590 82607 56802 82590 82607 82566 46969 7357 280)) (z:=(.st 83410 83412 57363 83410 83412 83402 47398 7428 282)) (by decide +kernel) rfl rfl)
    (leaf 52560 53072 (k:=9) (s:=(.st 83410 83412 57363 83410 83412 83402 47398 7428 282)) (z:=(.st 84245 57924 57924 84220 84245 84205 47879 7499 285)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 53072 53584 (k:=9) (s:=(.st 84245 57924 57924 84220 84245 84205 47879 7499 285)) (z:=(.st 85045 85036 58482 85045 85036 85019 48308 7568 291)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 53584 54096 (k:=9) (s:=(.st 85045 85036 58482 85045 85036 85019 48308 7568 291)) (z:=(.st 48659 85860 59034 85860 85855 85833 48659 7641 297)) (by decide +kernel) rfl rfl)
    (leaf 54096 54608 (k:=9) (s:=(.st 48659 85860 59034 85860 85855 85833 48659 7641 297)) (z:=(.st 59589 86675 59589 86675 86667 86647 49127 7714 298)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 54608 55120 (k:=9) (s:=(.st 59589 86675 59589 86675 86667 86647 49127 7714 298)) (z:=(.st 87465 2 60153 87465 87458 87439 49582 7790 305)) (by decide +kernel) rfl rfl)
    (leaf 55120 55632 (k:=9) (s:=(.st 87465 2 60153 87465 87458 87439 49582 7790 305)) (z:=(.st 88285 60702 60702 88285 88284 88286 49933 7864 308)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 55632 56144 (k:=9) (s:=(.st 88285 60702 60702 88285 88284 88286 49933 7864 308)) (z:=(.st 2 89100 61266 89100 89103 89056 50362 7937 310)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 56144 56656 (k:=9) (s:=(.st 2 89100 61266 89100 89103 89056 50362 7937 310)) (z:=(.st 61827 89915 61827 89900 89915 89837 50921 8010 314)) (by decide +kernel) rfl rfl)
    (leaf 56656 57168 (k:=9) (s:=(.st 61827 89915 61827 89900 89915 89837 50921 8010 314)) (z:=(.st 62388 90710 62388 90710 90706 90662 51298 8087 316)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 57168 57680 (k:=9) (s:=(.st 62388 90710 62388 90710 90706 90662 51298 8087 316)) (z:=(.st 2 91505 62973 91505 91504 91487 51857 8159 318)) (by decide +kernel) rfl rfl)
    (leaf 57680 58192 (k:=9) (s:=(.st 2 91505 62973 91505 91504 91487 51857 8159 318)) (z:=(.st 63534 92337 63534 92320 92337 92301 52364 8225 318)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 58192 58704 (k:=9) (s:=(.st 63534 92337 63534 92320 92337 92301 52364 8225 318)) (z:=(.st 93149 2 64101 93125 93149 93126 52793 8300 320)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 58704 59216 (k:=9) (s:=(.st 93149 2 64101 93125 93149 93126 52793 8300 320)) (z:=(.st 93947 64662 64662 93945 93947 93940 53261 8373 321)) (by decide +kernel) rfl rfl)
    (leaf 59216 59728 (k:=9) (s:=(.st 93947 64662 64662 93945 93947 93940 53261 8373 321)) (z:=(.st 53729 2 65211 94760 94780 94743 53729 8444 323)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 59728 60240 (k:=9) (s:=(.st 53729 2 65211 94760 94780 94743 53729 8444 323)) (z:=(.st 95590 95592 65757 95590 95592 95579 54106 8516 328)) (by decide +kernel) rfl rfl)
    (leaf 60240 60752 (k:=9) (s:=(.st 95590 95592 65757 95590 95592 95579 54106 8516 328)) (z:=(.st 96425 96349 66312 96415 96425 96349 54574 8587 330)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 60752 61264 (k:=9) (s:=(.st 96425 96349 66312 96415 96425 96349 54574 8587 330)) (z:=(.st 2 66876 66876 97240 97237 97196 54977 8657 334)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 61264 61776 (k:=9) (s:=(.st 2 66876 66876 97240 97237 97196 54977 8657 334)) (z:=(.st 98035 67443 67443 98035 98028 98032 55549 8728 337)) (by decide +kernel) rfl rfl)
    (leaf 61776 62288 (k:=9) (s:=(.st 98035 67443 67443 98035 98028 98032 55549 8728 337)) (z:=(.st 2 67986 67986 98830 98833 98824 56069 8804 342)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 62288 62800 (k:=9) (s:=(.st 2 67986 67986 98830 98833 98824 56069 8804 342)) (z:=(.st 2 68538 68538 99640 99645 99649 56498 8880 344)) (by decide +kernel) rfl rfl)
    (leaf 62800 63312 (k:=9) (s:=(.st 2 68538 68538 99640 99645 99649 56498 8880 344)) (z:=(.st 2 69084 69084 100465 100464 100463 56953 8952 346)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 63312 63824 (k:=9) (s:=(.st 2 69084 69084 100465 100464 100463 56953 8952 346)) (z:=(.st 101262 101265 69654 101265 101262 101222 57538 9025 350)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 63824 64336 (k:=9) (s:=(.st 101262 101265 69654 101265 101262 101222 57538 9025 350)) (z:=(.st 102075 2 70227 102075 102074 102058 57941 9095 352)) (by decide +kernel) rfl rfl)
    (leaf 64336 64848 (k:=9) (s:=(.st 102075 2 70227 102075 102074 102058 57941 9095 352)) (z:=(.st 102865 2 70782 102865 102858 102861 58448 9171 358)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 64848 65360 (k:=9) (s:=(.st 102865 2 70782 102865 102858 102861 58448 9171 358)) (z:=(.st 71349 103705 71349 103690 103705 103697 58942 9236 359)) (by decide +kernel) rfl rfl)
    (leaf 65360 65872 (k:=9) (s:=(.st 71349 103705 71349 103690 103705 103697 58942 9236 359)) (z:=(.st 2 71922 71922 104490 104489 104478 59267 9315 363)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 65872 66384 (k:=9) (s:=(.st 2 71922 71922 104490 104489 104478 59267 9315 363)) (z:=(.st 72462 105294 72462 105290 105294 105237 60008 9389 366)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 66384 66896 (k:=9) (s:=(.st 72462 105294 72462 105290 105294 105237 60008 9389 366)) (z:=(.st 106099 106095 73032 106095 106099 106073 60593 9458 368)) (by decide +kernel) rfl rfl)
    (leaf 66896 67920 (k:=10) (s:=(.st 106099 106095 73032 106095 106099 106073 60593 9458 368)) (z:=(.st 107730 107712 74142 107725 107730 107712 61438 9601 375)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 67920 68944 (k:=10) (s:=(.st 107730 107712 74142 107725 107730 107712 61438 9601 375)) (z:=(.st 109368 109365 75249 109365 109368 109307 62114 9751 384)) (by decide +kernel) rfl rfl)
    (leaf 68944 69968 (k:=10) (s:=(.st 109368 109365 75249 109365 109368 109307 62114 9751 384)) (z:=(.st 110992 111001 76344 111000 110992 111001 63076 9891 392)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 69968 70992 (k:=10) (s:=(.st 110992 111001 76344 111000 110992 111001 63076 9891 392)) (z:=(.st 112630 77478 77478 112620 112630 112618 63908 10033 399)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 70992 72016 (k:=10) (s:=(.st 112630 77478 77478 112620 112630 112618 63908 10033 399)) (z:=(.st 78567 114280 78567 114280 114275 114224 64727 10177 406)) (by decide +kernel) rfl rfl)
    (leaf 72016 73040 (k:=10) (s:=(.st 78567 114280 78567 114280 114275 114224 64727 10177 406)) (z:=(.st 2 115885 79692 115875 115885 115841 65572 10330 413)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 73040 74064 (k:=10) (s:=(.st 2 115885 79692 115875 115885 115841 65572 10330 413)) (z:=(.st 117467 80832 80832 117465 117467 117414 66599 10480 421)) (by decide +kernel) rfl rfl)
    (leaf 74064 75088 (k:=10) (s:=(.st 117467 80832 80832 117465 117467 117414 66599 10480 421)) (z:=(.st 81933 2 81933 119090 119091 119053 67444 10626 429)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 75088 76112 (k:=10) (s:=(.st 81933 2 81933 119090 119091 119053 67444 10626 429)) (z:=(.st 83022 120729 83022 120730 120729 120725 68536 10765 434)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 76112 77136 (k:=10) (s:=(.st 83022 120729 83022 120730 120729 120725 68536 10765 434)) (z:=(.st 122374 122370 84138 122370 122374 122342 69472 10906 438)) (by decide +kernel) rfl rfl)
    (leaf 77136 78160 (k:=10) (s:=(.st 122374 122370 84138 122370 122374 122342 69472 10906 438)) (z:=(.st 124015 123992 85248 124015 124026 123992 70369 11047 443)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 78160 79184 (k:=10) (s:=(.st 124015 123992 85248 124015 124026 123992 70369 11047 443)) (z:=(.st 125636 86364 86364 125635 125636 125642 71383 11189 450)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 79184 80208 (k:=10) (s:=(.st 125636 86364 86364 125635 125636 125642 71383 11189 450)) (z:=(.st 127265 87477 87477 127265 127281 127193 72319 11330 458)) (by decide +kernel) rfl rfl)
    (leaf 80208 81232 (k:=10) (s:=(.st 127265 87477 87477 127265 127281 127193 72319 11330 458)) (z:=(.st 128870 88617 88617 128865 128870 128843 73307 11477 463)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 81232 82256 (k:=10) (s:=(.st 128870 88617 88617 128865 128870 128843 73307 11477 463)) (z:=(.st 130522 89724 89724 130510 130522 130504 74048 11618 471)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 82256 83280 (k:=10) (s:=(.st 130522 89724 89724 130510 130522 130504 74048 11618 471)) (z:=(.st 132154 90828 90828 132150 132160 132154 74906 11760 477)) (by decide +kernel) rfl rfl)
    (leaf 83280 84304 (k:=10) (s:=(.st 132154 90828 90828 132150 132160 132154 74906 11760 477)) (z:=(.st 133780 133791 91944 133780 133791 133727 75881 11905 484)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 84304 85328 (k:=10) (s:=(.st 133780 133791 91944 133780 133791 133727 75881 11905 484)) (z:=(.st 135408 135400 93066 135400 135408 135399 76726 12051 489)) (by decide +kernel) rfl rfl)
    (leaf 85328 86352 (k:=10) (s:=(.st 135408 135400 93066 135400 135408 135399 76726 12051 489)) (z:=(.st 94167 2 94167 137045 137046 137038 77701 12193 493)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 86352 87376 (k:=10) (s:=(.st 94167 2 94167 137045 137046 137038 77701 12193 493)) (z:=(.st 138649 95283 95283 138645 138649 138644 78754 12340 500)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 87376 88400 (k:=10) (s:=(.st 138649 95283 95283 138645 138649 138644 78754 12340 500)) (z:=(.st 140273 2 96399 140260 140273 140228 79768 12487 505)) (by decide +kernel) rfl rfl)
    (leaf 88400 89424 (k:=10) (s:=(.st 140273 2 96399 140260 140273 140228 79768 12487 505)) (z:=(.st 97539 141885 97539 141885 141876 141878 80561 12631 512)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 89424 90448 (k:=10) (s:=(.st 97539 141885 97539 141885 141876 141878 80561 12631 512)) (z:=(.st 143507 2 98676 143505 143507 143429 81406 12778 520)) (by decide +kernel) rfl rfl)
    (leaf 90448 91472 (k:=10) (s:=(.st 143507 2 98676 143505 143507 143429 81406 12778 520)) (z:=(.st 145120 99798 99798 145120 145110 145101 82472 12917 528)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 91472 92496 (k:=10) (s:=(.st 145120 99798 99798 145120 145110 145101 82472 12917 528)) (z:=(.st 146735 146727 100923 146735 146727 146718 83239 13067 534)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 92496 93520 (k:=10) (s:=(.st 146735 146727 100923 146735 146727 146718 83239 13067 534)) (z:=(.st 148372 102027 102027 148355 148372 148357 84032 13212 544)) (by decide +kernel) rfl rfl)
    (leaf 93520 94544 (k:=10) (s:=(.st 148372 102027 102027 148355 148372 148357 84032 13212 544)) (z:=(.st 149982 149952 103161 149980 149982 149952 84929 13359 550)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 94544 95568 (k:=10) (s:=(.st 149982 149952 103161 149980 149982 149952 84929 13359 550)) (z:=(.st 85982 104262 104262 151610 151620 151624 85982 13499 554)) (by decide +kernel) rfl rfl)
    (leaf 95568 96592 (k:=10) (s:=(.st 85982 104262 104262 151610 151620 151624 85982 13499 554)) (z:=(.st 2 153235 105372 153235 153244 153219 86788 13652 557)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 96592 97616 (k:=10) (s:=(.st 2 153235 105372 153235 153244 153219 86788 13652 557)) (z:=(.st 154865 106494 106494 154865 154875 154836 87646 13799 560)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 97616 98640 (k:=10) (s:=(.st 154865 106494 106494 154865 154875 154836 87646 13799 560)) (z:=(.st 156520 156519 107607 156510 156520 156519 88504 13937 565)) (by decide +kernel) rfl rfl)
    (leaf 98640 99664 (k:=10) (s:=(.st 156520 156519 107607 156510 156520 156519 88504 13937 565)) (z:=(.st 158135 158137 108726 158135 158137 158114 89596 14081 570)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 99664 99920 (k:=8) (s:=(.st 158135 158137 108726 158135 158137 158114 89596 14081 570)) (z:=(.st 2 158530 109002 158530 158529 158477 89882 14122 571)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 99920 99984 (k:=6) (s:=(.st 2 158530 109002 158530 158529 158477 89882 14122 571)) (z:=(.st 2 158627 109071 158625 158627 158576 90064 14131 571)) (by decide +kernel) rfl rfl)
    (leaf 99984 100000 (k:=4) (s:=(.st 2 158627 109071 158625 158627 158576 90064 14131 571)) (z:=(.st 109089 158650 109089 158650 158648 158598 90064 14133 571)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 100000 101024 (k:=10) (s:=(.st 109089 158650 109089 158650 158648 158598 90064 14133 571)) (z:=(.st 160258 160255 110217 160255 160258 160226 90883 14284 577)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 101024 102048 (k:=10) (s:=(.st 160258 160255 110217 160255 160258 160226 90883 14284 577)) (z:=(.st 161870 161882 111348 161870 161882 161832 91702 14433 582)) (by decide +kernel) rfl rfl)
    (leaf 102048 103072 (k:=10) (s:=(.st 161870 161882 111348 161870 161882 161832 91702 14433 582)) (z:=(.st 2 163493 112482 163475 163485 163493 92599 14577 590)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 103072 104096 (k:=10) (s:=(.st 2 163493 112482 163475 163485 163493 92599 14577 590)) (z:=(.st 165102 165022 113613 165090 165102 165022 93301 14736 595)) (by decide +kernel) rfl rfl)
    (leaf 104096 105120 (k:=10) (s:=(.st 165102 165022 113613 165090 165102 165022 93301 14736 595)) (z:=(.st 166700 166617 114738 166700 166698 166617 94406 14881 600)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 105120 106144 (k:=10) (s:=(.st 166700 166617 114738 166700 166698 166617 94406 14881 600)) (z:=(.st 168212 115881 115881 168275 168294 168212 95342 15032 608)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 106144 107168 (k:=10) (s:=(.st 168212 115881 115881 168275 168294 168212 95342 15032 608)) (z:=(.st 2 169910 117003 169910 169918 169741 96343 15176 617)) (by decide +kernel) rfl rfl)
    (leaf 107168 108192 (k:=10) (s:=(.st 2 169910 117003 169910 169918 169741 96343 15176 617)) (z:=(.st 171540 171549 118116 171540 171549 171424 97318 15317 621)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 108192 109216 (k:=10) (s:=(.st 171540 171549 118116 171540 171549 171424 97318 15317 621)) (z:=(.st 173166 173165 119208 173165 173166 173008 98228 15468 627)) (by decide +kernel) rfl rfl)
    (leaf 109216 110240 (k:=10) (s:=(.st 173166 173165 119208 173165 173166 173008 98228 15468 627)) (z:=(.st 120282 174800 120282 174800 174797 174702 99112 15616 634)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 110240 111264 (k:=10) (s:=(.st 120282 174800 120282 174800 174797 174702 99112 15616 634)) (z:=(.st 176352 99983 121413 176400 176386 176352 99983 15768 640)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 111264 112288 (k:=10) (s:=(.st 176352 99983 121413 176400 176386 176352 99983 15768 640)) (z:=(.st 178025 122523 122523 178025 178024 177969 100841 15913 647)) (by decide +kernel) rfl rfl)
    (leaf 112288 113312 (k:=10) (s:=(.st 178025 122523 122523 178025 178024 177969 100841 15913 647)) (z:=(.st 123609 2 123609 179645 179655 179663 101803 16060 650)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 113312 114336 (k:=10) (s:=(.st 123609 2 123609 179645 179655 179663 101803 16060 650)) (z:=(.st 124746 181280 124746 181280 181279 181269 102778 16200 656)) (by decide +kernel) rfl rfl)
    (leaf 114336 115360 (k:=10) (s:=(.st 124746 181280 124746 181280 181279 181269 102778 16200 656)) (z:=(.st 125844 182924 125844 182905 182924 182908 103792 16340 661)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 115360 116384 (k:=10) (s:=(.st 125844 182924 125844 182905 182924 182908 103792 16340 661)) (z:=(.st 184536 184535 126939 184535 184527 184536 104806 16489 666)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 116384 117408 (k:=10) (s:=(.st 184536 184535 126939 184535 184527 184536 104806 16489 666)) (z:=(.st 105872 128061 128061 186160 186165 186164 105872 16625 674)) (by decide +kernel) rfl rfl)
    (leaf 117408 118432 (k:=10) (s:=(.st 105872 128061 128061 186160 186165 186164 105872 16625 674)) (z:=(.st 187759 187785 129174 187785 187782 187759 106808 16774 679)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 118432 119456 (k:=10) (s:=(.st 187759 187785 129174 187785 187782 187759 106808 16774 679)) (z:=(.st 2 189395 130299 189395 189392 189409 107692 16918 687)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 119456 120480 (k:=10) (s:=(.st 2 189395 130299 189395 189392 189409 107692 16918 687)) (z:=(.st 131409 191040 131409 191040 191030 191026 108628 17060 693)) (by decide +kernel) rfl rfl)
    (leaf 120480 121504 (k:=10) (s:=(.st 131409 191040 131409 191040 191030 191026 108628 17060 693)) (z:=(.st 192675 192643 132516 192670 192675 192643 109499 17200 701)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 121504 122528 (k:=10) (s:=(.st 192675 192643 132516 192670 192675 192643 109499 17200 701)) (z:=(.st 194320 194293 133638 194300 194320 194293 110266 17346 707)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 122528 123552 (k:=10) (s:=(.st 194320 194293 133638 194300 194320 194293 110266 17346 707)) (z:=(.st 111332 195935 134766 195935 195930 195921 111332 17490 708)) (by decide +kernel) rfl rfl)
    (leaf 123552 124576 (k:=10) (s:=(.st 111332 195935 134766 195935 195930 195921 111332 17490 708)) (z:=(.st 2 135873 135873 197545 197554 197494 112307 17641 713)) (by decide +kernel) rfl rfl))))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 124576 125600 (k:=10) (s:=(.st 2 135873 135873 197545 197554 197494 112307 17641 713)) (z:=(.st 137007 2 137007 199190 199199 199188 112957 17780 717)) (by decide +kernel) rfl rfl)
    (leaf 125600 126624 (k:=10) (s:=(.st 137007 2 137007 199190 199199 199188 112957 17780 717)) (z:=(.st 200850 200865 138123 200850 200865 200827 113737 17913 728)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 126624 127648 (k:=10) (s:=(.st 200850 200865 138123 200850 200865 200827 113737 17913 728)) (z:=(.st 202503 202490 139233 202490 202503 202444 114647 18055 735)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 127648 128672 (k:=10) (s:=(.st 202503 202490 139233 202490 202503 202444 114647 18055 735)) (z:=(.st 140361 2 140361 204120 204113 204094 115453 18199 741)) (by decide +kernel) rfl rfl)
    (leaf 128672 129696 (k:=10) (s:=(.st 140361 2 140361 204120 204113 204094 115453 18199 741)) (z:=(.st 205744 116428 141468 205740 205744 205678 116428 18348 747)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 129696 130720 (k:=10) (s:=(.st 205744 116428 141468 205740 205744 205678 116428 18348 747)) (z:=(.st 207368 207355 142584 207355 207368 207339 117377 18490 752)) (by decide +kernel) rfl rfl)
    (leaf 130720 131744 (k:=10) (s:=(.st 207368 207355 142584 207355 207368 207339 117377 18490 752)) (z:=(.st 143751 2 143751 208985 208971 208934 118066 18635 760)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 131744 132768 (k:=10) (s:=(.st 143751 2 143751 208985 208971 208934 118066 18635 760)) (z:=(.st 210584 144882 144882 210615 210616 210584 118859 18776 765)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 132768 133792 (k:=10) (s:=(.st 210584 144882 144882 210615 210616 210584 118859 18776 765)) (z:=(.st 212234 212255 145983 212255 212247 212234 120133 18912 767)) (by decide +kernel) rfl rfl)
    (leaf 133792 135840 (k:=11) (s:=(.st 212234 212255 145983 212255 212247 212234 120133 18912 767)) (z:=(.st 215509 148209 148209 215505 215509 215501 122174 19197 775)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 135840 137888 (k:=11) (s:=(.st 215509 148209 148209 215505 215509 215501 122174 19197 775)) (z:=(.st 2 218760 150468 218760 218757 218746 123994 19481 787)) (by decide +kernel) rfl rfl)
    (leaf 137888 139936 (k:=11) (s:=(.st 2 218760 150468 218760 218757 218746 123994 19481 787)) (z:=(.st 152706 221995 152706 221995 221991 221903 125749 19782 799)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 139936 141984 (k:=11) (s:=(.st 152706 221995 152706 221995 221991 221903 125749 19782 799)) (z:=(.st 154956 225210 154956 225210 225204 225203 127517 20080 809)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 141984 144032 (k:=11) (s:=(.st 154956 225210 154956 225210 225204 225203 127517 20080 809)) (z:=(.st 228492 228495 157191 228495 228501 228492 129194 20360 821)) (by decide +kernel) rfl rfl)
    (leaf 144032 146080 (k:=11) (s:=(.st 228492 228495 157191 228495 228501 228492 129194 20360 821)) (z:=(.st 231740 231742 159399 231740 231742 231737 131144 20652 835)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 146080 148128 (k:=11) (s:=(.st 231740 231742 159399 231740 231742 231737 131144 20652 835)) (z:=(.st 235000 235018 161631 235000 235018 234971 132886 20938 849)) (by decide +kernel) rfl rfl)
    (leaf 148128 150176 (k:=11) (s:=(.st 235000 235018 161631 235000 235018 234971 132886 20938 849)) (z:=(.st 163833 238285 163833 238285 238294 238282 134641 21220 863)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 150176 152224 (k:=11) (s:=(.st 163833 238285 163833 238285 238294 238282 134641 21220 863)) (z:=(.st 166098 241515 166098 241515 241507 241494 136487 21514 874)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 152224 154272 (k:=11) (s:=(.st 166098 241515 166098 241515 241507 241494 136487 21514 874)) (z:=(.st 2 168384 168384 244735 244734 244717 138632 21799 881)) (by decide +kernel) rfl rfl)
    (leaf 154272 156320 (k:=11) (s:=(.st 2 168384 168384 244735 244734 244717 138632 21799 881)) (z:=(.st 247961 170622 170622 247965 247961 247907 140608 22094 891)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 156320 158368 (k:=11) (s:=(.st 247961 170622 170622 247965 247961 247907 140608 22094 891)) (z:=(.st 251196 251209 172842 251190 251209 251196 142337 22389 905)) (by decide +kernel) rfl rfl)
    (leaf 158368 160416 (k:=11) (s:=(.st 251196 251209 172842 251190 251209 251196 142337 22389 905)) (z:=(.st 254457 254460 175086 254460 254457 254441 144014 22678 919)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 160416 162464 (k:=11) (s:=(.st 254457 254460 175086 254460 254457 254441 144014 22678 919)) (z:=(.st 177333 257685 177333 257685 257684 257664 146107 22968 928)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 162464 164512 (k:=11) (s:=(.st 177333 257685 177333 257685 257684 257664 146107 22968 928)) (z:=(.st 2 260925 179577 260925 260918 260920 147979 23258 939)) (by decide +kernel) rfl rfl)
    (leaf 164512 166560 (k:=11) (s:=(.st 2 260925 179577 260925 260918 260920 147979 23258 939)) (z:=(.st 2 181761 181761 264185 264187 264143 149656 23556 954)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 166560 168608 (k:=11) (s:=(.st 2 181761 181761 264185 264187 264143 149656 23556 954)) (z:=(.st 267407 2 184011 267405 267407 267399 151528 23846 970)) (by decide +kernel) rfl rfl)
    (leaf 168608 170656 (k:=11) (s:=(.st 267407 2 184011 267405 267407 267399 151528 23846 970)) (z:=(.st 270683 186216 186216 270680 270683 270666 153361 24133 981)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 170656 172704 (k:=11) (s:=(.st 270683 186216 186216 270680 270683 270666 153361 24133 981)) (z:=(.st 188484 273931 188484 273925 273931 273922 155233 24418 989)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 172704 174752 (k:=11) (s:=(.st 188484 273931 188484 273925 273931 273922 155233 24418 989)) (z:=(.st 190713 2 190713 277160 277165 277101 157274 24716 998)) (by decide +kernel) rfl rfl)
    (leaf 174752 176800 (k:=11) (s:=(.st 190713 2 190713 277160 277165 277101 157274 24716 998)) (z:=(.st 192924 280392 192924 280390 280392 280302 159367 25011 1009)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 176800 178848 (k:=11) (s:=(.st 192924 280392 192924 280390 280392 280302 159367 25011 1009)) (z:=(.st 283645 283647 195186 283645 283647 283602 161278 25293 1018)) (by decide +kernel) rfl rfl)
    (leaf 178848 180896 (k:=11) (s:=(.st 283645 283647 195186 283645 283647 283602 161278 25293 1018)) (z:=(.st 197427 286888 197427 286880 286888 286836 163111 25584 1029)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 180896 182944 (k:=11) (s:=(.st 197427 286888 197427 286880 286888 286836 163111 25584 1029)) (z:=(.st 290150 290037 199641 290145 290150 290037 164723 25877 1045)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 182944 184992 (k:=11) (s:=(.st 290150 290037 199641 290145 290150 290037 164723 25877 1045)) (z:=(.st 293365 293391 201858 293365 293391 293304 166673 26169 1061)) (by decide +kernel) rfl rfl)
    (leaf 184992 187040 (k:=11) (s:=(.st 293365 293391 201858 293365 293391 293304 166673 26169 1061)) (z:=(.st 296680 296681 204096 296680 296681 296648 168506 26437 1070)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 187040 189088 (k:=11) (s:=(.st 296680 296681 204096 296680 296681 296648 168506 26437 1070)) (z:=(.st 299926 206322 206322 299940 299957 299926 170404 26719 1081)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 189088 191136 (k:=11) (s:=(.st 299926 206322 206322 299940 299957 299926 170404 26719 1081)) (z:=(.st 303204 172367 208578 303205 303191 303204 172367 26999 1093)) (by decide +kernel) rfl rfl)
    (leaf 191136 193184 (k:=11) (s:=(.st 303204 172367 208578 303205 303191 303204 172367 26999 1093)) (z:=(.st 174122 306465 210789 306465 306460 306372 174122 27295 1107)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 193184 195232 (k:=11) (s:=(.st 174122 306465 210789 306465 306460 306372 174122 27295 1107)) (z:=(.st 309720 309736 213018 309720 309736 309716 175708 27581 1120)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 195232 197280 (k:=11) (s:=(.st 309720 309736 213018 309720 309736 309716 175708 27581 1120)) (z:=(.st 312945 312963 215262 312945 312963 312961 177437 27880 1131)) (by decide +kernel) rfl rfl)
    (leaf 197280 199328 (k:=11) (s:=(.st 312945 312963 215262 312945 312963 312961 177437 27880 1131)) (z:=(.st 316173 2 217509 316175 316190 316173 179686 28163 1142)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 199328 199840 (k:=9) (s:=(.st 316173 2 217509 316175 316190 316173 179686 28163 1142)) (z:=(.st 218073 316990 218073 316990 316981 316943 180193 28239 1144)) (by decide +kernel) rfl rfl)
    (leaf 199840 199968 (k:=7) (s:=(.st 218073 316990 218073 316990 316981 316943 180193 28239 1144)) (z:=(.st 218214 317191 218214 317185 317191 317174 180349 28255 1145)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 199968 200000 (k:=5) (s:=(.st 218214 317191 218214 317185 317191 317174 180349 28255 1145)) (z:=(.st 317235 317247 218256 317235 317247 317218 180388 28258 1145)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 200000 202048 (k:=11) (s:=(.st 317235 317247 218256 317235 317247 317218 180388 28258 1145)) (z:=(.st 320470 320474 220488 320470 320474 320452 182156 28550 1161)) (by decide +kernel) rfl rfl)
    (leaf 202048 204096 (k:=11) (s:=(.st 320470 320474 220488 320470 320474 320452 182156 28550 1161)) (z:=(.st 323697 2 222699 323700 323701 323697 183976 28850 1175)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 204096 206144 (k:=11) (s:=(.st 323697 2 222699 323700 323701 323697 183976 28850 1175)) (z:=(.st 326960 326963 224946 326960 326963 326931 185588 29132 1196)) (by decide +kernel) rfl rfl)
    (leaf 206144 208192 (k:=11) (s:=(.st 326960 326963 224946 326960 326963 326931 185588 29132 1196)) (z:=(.st 330187 227166 227166 330225 330218 330187 187447 29423 1205)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 208192 210240 (k:=11) (s:=(.st 330187 227166 227166 330225 330218 330187 187447 29423 1205)) (z:=(.st 333470 333473 229407 333470 333473 333388 189137 29721 1215)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 210240 212288 (k:=11) (s:=(.st 333470 333473 229407 333470 333473 333388 189137 29721 1215)) (z:=(.st 336728 231657 231657 336710 336728 336677 190853 30013 1224)) (by decide +kernel) rfl rfl)
    (leaf 212288 214336 (k:=11) (s:=(.st 336728 231657 231657 336710 336728 336677 190853 30013 1224)) (z:=(.st 233892 339960 233892 339960 339955 339944 192634 30302 1239)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 214336 216384 (k:=11) (s:=(.st 233892 339960 233892 339960 339955 339944 192634 30302 1239)) (z:=(.st 2 236154 236154 343205 343203 343156 194272 30592 1253)) (by decide +kernel) rfl rfl)
    (leaf 216384 218432 (k:=11) (s:=(.st 2 236154 236154 343205 343203 343156 194272 30592 1253)) (z:=(.st 346495 2 238374 346495 346493 346467 196261 30870 1259)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 218432 220480 (k:=11) (s:=(.st 346495 2 238374 346495 346493 346467 196261 30870 1259)) (z:=(.st 349750 349762 240609 349750 349762 349679 198146 31155 1271)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 220480 222528 (k:=11) (s:=(.st 349750 349762 240609 349750 349762 349679 198146 31155 1271)) (z:=(.st 352996 352995 242808 352995 352996 352913 199901 31456 1285)) (by decide +kernel) rfl rfl)
    (leaf 222528 224576 (k:=11) (s:=(.st 352996 352995 242808 352995 352996 352913 199901 31456 1285)) (z:=(.st 356251 356246 245031 356250 356251 356246 201617 31747 1296)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 224576 226624 (k:=11) (s:=(.st 356251 356246 245031 356250 356251 356246 201617 31747 1296)) (z:=(.st 359515 359520 247242 359515 359520 359469 203606 32035 1304)) (by decide +kernel) rfl rfl)
    (leaf 226624 228672 (k:=11) (s:=(.st 359515 359520 247242 359515 359520 359469 203606 32035 1304)) (z:=(.st 249429 362736 249429 362730 362740 362736 205673 32335 1317)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 228672 230720 (k:=11) (s:=(.st 249429 362736 249429 362730 362740 362736 205673 32335 1317)) (z:=(.st 251682 365995 251682 365990 365995 365959 207532 32619 1327)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 230720 232768 (k:=11) (s:=(.st 251682 365995 251682 365990 365995 365959 207532 32619 1327)) (z:=(.st 2 253917 253917 369265 369285 369281 209248 32899 1338)) (by decide +kernel) rfl rfl)
    (leaf 232768 234816 (k:=11) (s:=(.st 2 253917 253917 369265 369285 369281 209248 32899 1338)) (z:=(.st 372570 372589 256098 372565 372589 372570 210964 33187 1349)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 234816 236864 (k:=11) (s:=(.st 372570 372589 256098 372565 372589 372570 210964 33187 1349)) (z:=(.st 258318 375855 258318 375855 375851 375848 212563 33470 1364)) (by decide +kernel) rfl rfl)
    (leaf 236864 238912 (k:=11) (s:=(.st 258318 375855 258318 375855 375851 375848 212563 33470 1364)) (z:=(.st 260571 379100 260571 379100 379106 379027 214474 33760 1376)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 238912 240960 (k:=11) (s:=(.st 260571 379100 260571 379100 379106 379027 214474 33760 1376)) (z:=(.st 382217 2 262809 382325 382340 382217 216541 34054 1386)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 240960 243008 (k:=11) (s:=(.st 382217 2 262809 382325 382340 382217 216541 34054 1386)) (z:=(.st 385588 385585 265038 385585 385588 385561 218387 34334 1398)) (by decide +kernel) rfl rfl)
    (leaf 243008 245056 (k:=11) (s:=(.st 385588 385585 265038 385585 385588 385561 218387 34334 1398)) (z:=(.st 267252 388885 267252 388870 388885 388883 220298 34611 1408)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 245056 247104 (k:=11) (s:=(.st 267252 388885 267252 388870 388885 388883 220298 34611 1408)) (z:=(.st 392160 222092 269466 392160 392161 392062 222092 34901 1418)) (by decide +kernel) rfl rfl)
    (leaf 247104 249152 (k:=11) (s:=(.st 392160 222092 269466 392160 392161 392062 222092 34901 1418)) (z:=(.st 395384 395400 271713 395400 395409 395384 223808 35192 1429)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 249152 251200 (k:=11) (s:=(.st 395384 395400 271713 395400 395409 395384 223808 35192 1429)) (z:=(.st 273957 398635 273957 398635 398636 398574 225784 35485 1438)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 251200 253248 (k:=11) (s:=(.st 273957 398635 273957 398635 398636 398574 225784 35485 1438)) (z:=(.st 401890 401898 276174 401890 401898 401885 227669 35773 1448)) (by decide +kernel) rfl rfl)
    (leaf 253248 255296 (k:=11) (s:=(.st 401890 401898 276174 401890 401898 401885 227669 35773 1448)) (z:=(.st 405160 278412 278412 405160 405153 405141 229463 36053 1463)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 255296 257344 (k:=11) (s:=(.st 405160 278412 278412 405160 405153 405141 229463 36053 1463)) (z:=(.st 408395 280656 280656 408395 408387 408364 231647 36341 1471)) (by decide +kernel) rfl rfl)
    (leaf 257344 259392 (k:=11) (s:=(.st 408395 280656 280656 408395 408387 408364 231647 36341 1471)) (z:=(.st 411645 2 282873 411645 411649 411609 233402 36634 1481)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 259392 261440 (k:=11) (s:=(.st 411645 2 282873 411645 411649 411609 233402 36634 1481)) (z:=(.st 285078 414930 285078 414930 414918 414887 235196 36917 1498)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 261440 263488 (k:=11) (s:=(.st 285078 414930 285078 414930 414918 414887 235196 36917 1498)) (z:=(.st 2 287289 287289 418160 418173 418121 237107 37213 1509)) (by decide +kernel) rfl rfl)
    (leaf 263488 265536 (k:=11) (s:=(.st 2 287289 287289 418160 418173 418121 237107 37213 1509)) (z:=(.st 421377 2 289539 421390 421400 421377 239161 37501 1519)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 265536 267584 (k:=11) (s:=(.st 421377 2 289539 421390 421400 421377 239161 37501 1519)) (z:=(.st 424660 424662 291798 424660 424662 424567 241124 37784 1526)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 267584 271680 (k:=12) (s:=(.st 424660 424662 291798 424660 424662 424567 241124 37784 1526)) (z:=(.st 431134 244439 296292 431120 431130 431134 244439 38373 1553)) (by decide +kernel) rfl rfl)
    (leaf 271680 275776 (k:=12) (s:=(.st 431134 244439 296292 431120 431130 431134 244439 38373 1553)) (z:=(.st 437595 437591 300732 437595 437591 437558 248417 38961 1576)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 275776 279872 (k:=12) (s:=(.st 437595 437591 300732 437595 437591 437558 248417 38961 1576)) (z:=(.st 444073 2 305199 444065 444073 444048 252031 39547 1604)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 279872 283968 (k:=12) (s:=(.st 444073 2 305199 444065 444073 444048 252031 39547 1604)) (z:=(.st 309642 450646 309642 450610 450646 450593 255463 40122 1624)) (by decide +kernel) rfl rfl)
    (leaf 283968 288064 (k:=12) (s:=(.st 309642 450646 309642 450610 450646 450593 255463 40122 1624)) (z:=(.st 314121 457120 314121 457120 457114 457039 259571 40689 1647)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 288064 292160 (k:=12) (s:=(.st 314121 457120 314121 457120 457114 457039 259571 40689 1647)) (z:=(.st 463585 463562 318597 463585 463596 463562 263276 41269 1673)) (by decide +kernel) rfl rfl)
    (leaf 292160 296256 (k:=12) (s:=(.st 463585 463562 318597 463585 463596 463562 263276 41269 1673)) (z:=(.st 323031 2 323031 470140 470155 470107 267137 41834 1692)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 296256 300352 (k:=12) (s:=(.st 323031 2 323031 470140 470155 470107 267137 41834 1692)) (z:=(.st 2 327468 327468 476675 476693 476674 270712 42408 1715)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 300352 304448 (k:=12) (s:=(.st 2 327468 327468 476675 476693 476674 270712 42408 1715)) (z:=(.st 331953 483215 331953 483215 483217 483142 274378 42982 1731)) (by decide +kernel) rfl rfl)
    (leaf 304448 308544 (k:=12) (s:=(.st 331953 483215 331953 483215 483217 483142 274378 42982 1731)) (z:=(.st 336408 489690 336408 489690 489678 489676 278447 43561 1752)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 308544 312640 (k:=12) (s:=(.st 336408 489690 336408 489690 489678 489676 278447 43561 1752)) (z:=(.st 340878 496235 340878 496235 496230 496177 282113 44127 1774)) (by decide +kernel) rfl rfl)
    (leaf 312640 316736 (k:=12) (s:=(.st 340878 496235 340878 496235 496230 496177 282113 44127 1774)) (z:=(.st 502725 502678 345348 502725 502726 502678 286052 44697 1799)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 316736 320832 (k:=12) (s:=(.st 502725 502678 345348 502725 502726 502678 286052 44697 1799)) (z:=(.st 349806 509210 349806 509210 509222 509212 289588 45277 1827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 320832 324928 (k:=12) (s:=(.st 349806 509210 349806 509210 509222 509212 289588 45277 1827)) (z:=(.st 515825 515837 354168 515825 515837 515779 293176 45844 1846)) (by decide +kernel) rfl rfl)
    (leaf 324928 329024 (k:=12) (s:=(.st 515825 515837 354168 515825 515837 515779 293176 45844 1846)) (z:=(.st 358671 2 358671 522335 522333 522302 296894 46412 1870)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 329024 333120 (k:=12) (s:=(.st 358671 2 358671 522335 522333 522302 296894 46412 1870)) (z:=(.st 2 528864 363117 528855 528864 528814 300638 46988 1891)) (by decide +kernel) rfl rfl)
    (leaf 333120 337216 (k:=12) (s:=(.st 2 528864 363117 528855 528864 528814 300638 46988 1891)) (z:=(.st 535300 535304 367611 535300 535304 535238 304538 47577 1913)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 337216 341312 (k:=12) (s:=(.st 535300 535304 367611 535300 535304 535238 304538 47577 1913)) (z:=(.st 2 372051 372051 541805 541821 541673 308243 48159 1939)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 341312 345408 (k:=12) (s:=(.st 2 372051 372051 541805 541821 541673 308243 48159 1939)) (z:=(.st 548305 548324 376452 548305 548324 548251 312104 48734 1967)) (by decide +kernel) rfl rfl)
    (leaf 345408 349504 (k:=12) (s:=(.st 548305 548324 376452 548305 548324 548251 312104 48734 1967)) (z:=(.st 554806 554805 380943 554805 554806 554763 315653 49313 1993)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 349504 353600 (k:=12) (s:=(.st 554806 554805 380943 554805 554806 554763 315653 49313 1993)) (z:=(.st 561297 561305 385452 561305 561302 561297 318851 49895 2017)) (by decide +kernel) rfl rfl)
    (leaf 353600 357696 (k:=12) (s:=(.st 561297 561305 385452 561305 561302 561297 318851 49895 2017)) (z:=(.st 567815 389931 389931 567815 567840 567831 322517 50457 2047)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 357696 361792 (k:=12) (s:=(.st 567815 389931 389931 567815 567840 567831 322517 50457 2047)) (z:=(.st 2 574330 394392 574330 574329 574321 326092 51040 2069)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 361792 365888 (k:=12) (s:=(.st 2 574330 394392 574330 574329 574321 326092 51040 2069)) (z:=(.st 398868 580865 398868 580865 580874 580866 329537 51607 2095)) (by decide +kernel) rfl rfl)
    (leaf 365888 369984 (k:=12) (s:=(.st 398868 580865 398868 580865 580874 580866 329537 51607 2095)) (z:=(.st 587398 587375 403338 587375 587398 587378 333086 52183 2119)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 369984 374080 (k:=12) (s:=(.st 587398 587375 403338 587375 587398 587378 333086 52183 2119)) (z:=(.st 2 407817 407817 593925 593929 593912 336739 52750 2139)) (by decide +kernel) rfl rfl)
    (leaf 374080 378176 (k:=12) (s:=(.st 2 407817 407817 593925 593929 593912 336739 52750 2139)) (z:=(.st 600470 600488 412212 600470 600488 600457 340301 53328 2162)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 378176 382272 (k:=12) (s:=(.st 600470 600488 412212 600470 600488 600457 340301 53328 2162)) (z:=(.st 606995 416643 416643 606995 607005 607002 344266 53899 2182)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 382272 386368 (k:=12) (s:=(.st 606995 416643 416643 606995 607005 607002 344266 53899 2182)) (z:=(.st 421074 613465 421074 613465 613480 613393 348218 54489 2208)) (by decide +kernel) rfl rfl)
    (leaf 386368 390464 (k:=12) (s:=(.st 421074 613465 421074 613465 613480 613393 348218 54489 2208)) (z:=(.st 352196 425532 425532 619950 619962 619960 352196 55063 2228)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 390464 394560 (k:=12) (s:=(.st 352196 425532 425532 619950 619962 619960 352196 55063 2228)) (z:=(.st 430011 626470 430011 626470 626465 626417 355862 55640 2250)) (by decide +kernel) rfl rfl)
    (leaf 394560 398656 (k:=12) (s:=(.st 430011 626470 430011 626470 626465 626417 355862 55640 2250)) (z:=(.st 434493 2 434493 633005 633024 632984 359437 56201 2273)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 398656 402752 (k:=12) (s:=(.st 434493 2 434493 633005 633024 632984 359437 56201 2273)) (z:=(.st 639527 438957 438957 639525 639527 639463 363389 56770 2295)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 402752 406848 (k:=12) (s:=(.st 639527 438957 438957 639525 639527 639463 363389 56770 2295)) (z:=(.st 645990 645988 443463 645990 645988 645986 367016 57352 2321)) (by decide +kernel) rfl rfl)
    (leaf 406848 410944 (k:=12) (s:=(.st 645990 645988 443463 645990 645988 645986 367016 57352 2321)) (z:=(.st 652515 652454 447933 652515 652512 652454 370474 57931 2343)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 410944 415040 (k:=12) (s:=(.st 652515 652454 447933 652515 652512 652454 370474 57931 2343)) (z:=(.st 659025 659036 452367 659025 659036 659021 374153 58513 2362)) (by decide +kernel) rfl rfl)
    (leaf 415040 419136 (k:=12) (s:=(.st 659025 659036 452367 659025 659036 659021 374153 58513 2362)) (z:=(.st 456801 2 456801 665565 665567 665544 378001 59083 2382)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 419136 423232 (k:=12) (s:=(.st 456801 2 456801 665565 665567 665544 378001 59083 2382)) (z:=(.st 2 672095 461271 672095 672098 672023 381407 59665 2401)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 423232 427328 (k:=12) (s:=(.st 2 672095 461271 672095 672098 672023 381407 59665 2401)) (z:=(.st 678635 678650 465702 678635 678650 678612 385333 60227 2423)) (by decide +kernel) rfl rfl)
    (leaf 427328 431424 (k:=12) (s:=(.st 678635 678650 465702 678635 678650 678612 385333 60227 2423)) (z:=(.st 470166 685167 470166 685165 685167 685157 389012 60797 2446)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 431424 435520 (k:=12) (s:=(.st 470166 685167 470166 685165 685167 685157 389012 60797 2446)) (z:=(.st 474627 691690 474627 691690 691684 691669 392639 61369 2467)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 435520 439616 (k:=12) (s:=(.st 474627 691690 474627 691690 691684 691669 392639 61369 2467)) (z:=(.st 698155 698148 479103 698155 698166 698148 396383 61962 2485)) (by decide +kernel) rfl rfl)
    (leaf 439616 443712 (k:=12) (s:=(.st 698155 698148 479103 698155 698166 698148 396383 61962 2485)) (z:=(.st 483543 2 483543 704675 704690 704649 399737 62549 2507)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 443712 447808 (k:=12) (s:=(.st 483543 2 483543 704675 704690 704649 399737 62549 2507)) (z:=(.st 711180 711193 488031 711180 711193 711062 403442 63136 2525)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 447808 451904 (k:=12) (s:=(.st 711180 711193 488031 711180 711193 711062 403442 63136 2525)) (z:=(.st 492519 2 492519 717660 717675 717673 407186 63704 2549)) (by decide +kernel) rfl rfl)
    (leaf 451904 456000 (k:=12) (s:=(.st 492519 2 492519 717660 717675 717673 407186 63704 2549)) (z:=(.st 724199 2 496938 724195 724199 724174 410891 64288 2568)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 456000 460096 (k:=12) (s:=(.st 724199 2 496938 724195 724199 724174 410891 64288 2568)) (z:=(.st 730680 730681 501384 730680 730681 730631 414518 64883 2589)) (by decide +kernel) rfl rfl)
    (leaf 460096 464192 (k:=12) (s:=(.st 730680 730681 501384 730680 730681 730631 414518 64883 2589)) (z:=(.st 2 505884 505884 737095 737100 737033 418249 65485 2613)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 464192 468288 (k:=12) (s:=(.st 2 505884 505884 737095 737100 737033 418249 65485 2613)) (z:=(.st 743610 743578 510306 743605 743610 743578 421954 66063 2637)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 468288 472384 (k:=12) (s:=(.st 743610 743578 510306 743605 743610 743578 421954 66063 2637)) (z:=(.st 750165 750176 514743 750165 750176 750123 425386 66639 2657)) (by decide +kernel) rfl rfl)
    (leaf 472384 476480 (k:=12) (s:=(.st 750165 750176 514743 750165 750176 750123 425386 66639 2657)) (z:=(.st 2 756695 519201 756695 756700 756668 428779 67213 2684)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 476480 480576 (k:=12) (s:=(.st 2 756695 519201 756695 756700 756668 428779 67213 2684)) (z:=(.st 763158 763238 523662 763230 763238 763158 432484 67783 2707)) (by decide +kernel) rfl rfl)
    (leaf 480576 484672 (k:=12) (s:=(.st 763158 763238 523662 763230 763238 763158 432484 67783 2707)) (z:=(.st 769681 2 528102 769710 769727 769681 436319 68368 2727)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 484672 488768 (k:=12) (s:=(.st 769681 2 528102 769710 769727 769681 436319 68368 2727)) (z:=(.st 776235 2 532536 776235 776230 776237 439478 68963 2750)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 488768 492864 (k:=12) (s:=(.st 776235 2 532536 776235 776230 776237 439478 68963 2750)) (z:=(.st 536982 782720 536982 782720 782726 782672 443248 69554 2769)) (by decide +kernel) rfl rfl)
    (leaf 492864 496960 (k:=12) (s:=(.st 536982 782720 536982 782720 782726 782672 443248 69554 2769)) (z:=(.st 541473 2 541473 789155 789152 789151 446641 70160 2795)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 496960 499008 (k:=11) (s:=(.st 541473 2 541473 789155 789152 789151 446641 70160 2795)) (z:=(.st 2 792407 543699 792405 792407 792363 448279 70455 2809)) (by decide +kernel) rfl rfl)
    (leaf 499008 499520 (k:=9) (s:=(.st 2 792407 543699 792405 792407 792363 448279 70455 2809)) (z:=(.st 793232 544266 544266 793230 793240 793232 448604 70521 2812)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 499520 499776 (k:=8) (s:=(.st 793232 544266 544266 793230 793240 793232 448604 70521 2812)) (z:=(.st 793640 793639 544557 793640 793639 793573 448838 70560 2812)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 499776 499904 (k:=7) (s:=(.st 793640 793639 544557 793640 793639 793573 448838 70560 2812)) (z:=(.st 544704 793840 544704 793840 793835 793804 448981 70577 2813)) (by decide +kernel) rfl rfl)
    (leaf 499904 499968 (k:=6) (s:=(.st 544704 793840 544704 793840 793835 793804 448981 70577 2813)) (z:=(.st 793935 793940 544776 793935 793940 793892 449033 70587 2813)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 499968 500000 (k:=5) (s:=(.st 793935 793940 544776 793935 793940 793892 449033 70587 2813)) (z:=(.st 793990 544818 544818 793990 793989 793914 449072 70591 2813)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 500000 504096 (k:=12) (s:=(.st 793990 544818 544818 793990 793989 793914 449072 70591 2813)) (z:=(.st 549267 800510 549267 800510 800520 800503 452387 71172 2835)) (by decide +kernel) rfl rfl)
    (leaf 504096 508192 (k:=12) (s:=(.st 549267 800510 549267 800510 800520 800503 452387 71172 2835)) (z:=(.st 807009 806949 553743 807010 807009 806949 456157 71750 2860)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 508192 512288 (k:=12) (s:=(.st 807009 806949 553743 807010 807009 806949 456157 71750 2860)) (z:=(.st 558189 2 558189 813445 813442 813439 459667 72352 2892)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 512288 516384 (k:=12) (s:=(.st 558189 2 558189 813445 813442 813439 459667 72352 2892)) (z:=(.st 819924 819841 562659 819900 819924 819841 463567 72938 2917)) (by decide +kernel) rfl rfl)
    (leaf 516384 520480 (k:=12) (s:=(.st 819924 819841 562659 819900 819924 819841 463567 72938 2917)) (z:=(.st 826385 567114 567114 826385 826378 826309 467207 73526 2944)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 520480 524576 (k:=12) (s:=(.st 826385 567114 567114 826385 826378 826309 467207 73526 2944)) (z:=(.st 832870 832881 571596 832870 832881 832821 470938 74107 2963)) (by decide +kernel) rfl rfl)
    (leaf 524576 528672 (k:=12) (s:=(.st 832870 832881 571596 832870 832881 832821 470938 74107 2963)) (z:=(.st 576063 839385 576063 839385 839384 839344 474721 74681 2983)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 528672 532768 (k:=12) (s:=(.st 576063 839385 576063 839385 839384 839344 474721 74681 2983)) (z:=(.st 845922 845925 580476 845925 845922 845856 478634 75256 3002)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 532768 540960 (k:=13) (s:=(.st 845922 845925 580476 845925 845922 845856 478634 75256 3002)) (z:=(.st 858865 589404 589404 858865 858851 858847 485732 76433 3056)) (by decide +kernel) rfl rfl)
    (leaf 540960 549152 (k:=13) (s:=(.st 858865 589404 589404 858865 858851 858847 485732 76433 3056)) (z:=(.st 871878 871684 598341 871870 871878 871684 493051 77601 3101)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 549152 557344 (k:=13) (s:=(.st 871878 871684 598341 871870 871878 871684 493051 77601 3101)) (z:=(.st 884873 607323 607323 884870 884863 884873 500123 78751 3144)) (by decide +kernel) rfl rfl)
    (leaf 557344 565536 (k:=13) (s:=(.st 884873 607323 607323 884870 884863 884873 500123 78751 3144)) (z:=(.st 897860 616236 616236 897860 897869 897842 507481 79919 3190)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 565536 573728 (k:=13) (s:=(.st 897860 616236 616236 897860 897869 897842 507481 79919 3190)) (z:=(.st 910910 1 625179 910910 910903 910888 514813 81058 3236)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 573728 581920 (k:=13) (s:=(.st 910910 1 625179 910910 910903 910888 514813 81058 3236)) (z:=(.st 923935 2 634071 923935 923930 923901 522223 82209 3289)) (by decide +kernel) rfl rfl)
    (leaf 581920 590112 (k:=13) (s:=(.st 923935 2 634071 923935 923930 923901 522223 82209 3289)) (z:=(.st 936738 936905 643059 936905 936908 936738 529399 83378 3334)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 590112 598304 (k:=13) (s:=(.st 936738 936905 643059 936905 936908 936738 529399 83378 3334)) (z:=(.st 949815 949773 651999 949815 949816 949773 536744 84562 3382)) (by decide +kernel) rfl rfl)
    (leaf 598304 606496 (k:=13) (s:=(.st 949815 949773 651999 949815 949816 949773 536744 84562 3382)) (z:=(.st 962735 2 660987 962735 962745 962698 544414 85734 3420)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 606496 614688 (k:=13) (s:=(.st 962735 2 660987 962735 962745 962698 544414 85734 3420)) (z:=(.st 975815 669903 669903 975815 975828 975799 551486 86879 3462)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 614688 622880 (k:=13) (s:=(.st 975815 669903 669903 975815 975828 975799 551486 86879 3462)) (z:=(.st 1 988850 678771 988850 988848 988823 558818 88038 3510)) (by decide +kernel) rfl rfl)
    (leaf 622880 631072 (k:=13) (s:=(.st 1 988850 678771 988850 988848 988823 558818 88038 3510)) (z:=(.st 2 1001861 687717 1001865 1001861 1001836 565877 89192 3563)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 631072 639264 (k:=13) (s:=(.st 2 1001861 687717 1001865 1001861 1001836 565877 89192 3563)) (z:=(.st 2 696693 696693 1014935 1014944 1014926 573092 90313 3612)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 639264 647456 (k:=13) (s:=(.st 2 696693 696693 1014935 1014944 1014926 573092 90313 3612)) (z:=(.st 1027972 1028005 705624 1028005 1028013 1027972 580177 91455 3659)) (by decide +kernel) rfl rfl)
    (leaf 647456 655648 (k:=13) (s:=(.st 1027972 1028005 705624 1028005 1028013 1027972 580177 91455 3659)) (z:=(.st 1040977 2 714612 1040965 1040977 1040919 587353 92615 3714)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 655648 663840 (k:=13) (s:=(.st 1040977 2 714612 1040965 1040977 1040919 587353 92615 3714)) (z:=(.st 1054005 2 723522 1054005 1053997 1053987 594802 93766 3756)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 663840 672032 (k:=13) (s:=(.st 1054005 2 723522 1054005 1053997 1053987 594802 93766 3756)) (z:=(.st 1067087 732429 732429 1067085 1067087 1067033 601757 94916 3799)) (by decide +kernel) rfl rfl)
    (leaf 672032 680224 (k:=13) (s:=(.st 1067087 732429 732429 1067085 1067087 1067033 601757 94916 3799)) (z:=(.st 1080128 741339 741339 1080125 1080128 1080024 609271 96069 3836)) (by decide +kernel) rfl rfl)))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 680224 688416 (k:=13) (s:=(.st 1080128 741339 741339 1080125 1080128 1080024 609271 96069 3836)) (z:=(.st 1093200 1093197 750216 1093200 1093197 1093202 616174 97220 3885)) (by decide +kernel) rfl rfl)
    (leaf 688416 696608 (k:=13) (s:=(.st 1093200 1093197 750216 1093200 1093197 1093202 616174 97220 3885)) (z:=(.st 1106165 1106168 759162 1106165 1106168 1106127 623584 98390 3927)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 696608 704800 (k:=13) (s:=(.st 1106165 1106168 759162 1106165 1106168 1106127 623584 98390 3927)) (z:=(.st 1119209 2 768066 1119185 1119209 1119173 631228 99534 3975)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 704800 712992 (k:=13) (s:=(.st 1119209 2 768066 1119185 1119209 1119173 631228 99534 3975)) (z:=(.st 1132243 777039 777039 1132230 1132243 1132219 638014 100682 4024)) (by decide +kernel) rfl rfl)
    (leaf 712992 721184 (k:=13) (s:=(.st 1132243 777039 777039 1132230 1132243 1132219 638014 100682 4024)) (z:=(.st 645658 1145265 785949 1145265 1145270 1145232 645658 101811 4085)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 721184 729376 (k:=13) (s:=(.st 645658 1145265 785949 1145265 1145270 1145232 645658 101811 4085)) (z:=(.st 1158201 2 794868 1158240 1158241 1158201 652808 102989 4132)) (by decide +kernel) rfl rfl)
    (leaf 729376 737568 (k:=13) (s:=(.st 1158201 2 794868 1158240 1158241 1158201 652808 102989 4132)) (z:=(.st 803799 2 803799 1171255 1171254 1171258 659776 104148 4182)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 737568 745760 (k:=13) (s:=(.st 803799 2 803799 1171255 1171254 1171258 659776 104148 4182)) (z:=(.st 1184245 812718 812718 1184245 1184246 1184227 667433 105311 4223)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 745760 753952 (k:=13) (s:=(.st 1184245 812718 812718 1184245 1184246 1184227 667433 105311 4223)) (z:=(.st 1197294 1197284 821619 1197290 1197294 1197284 674921 106454 4267)) (by decide +kernel) rfl rfl)
    (leaf 753952 762144 (k:=13) (s:=(.st 1197294 1197284 821619 1197290 1197294 1197284 674921 106454 4267)) (z:=(.st 2 830616 830616 1210290 1210307 1210319 681889 107605 4318)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 762144 770336 (k:=13) (s:=(.st 2 830616 830616 1210290 1210307 1210319 681889 107605 4318)) (z:=(.st 1223292 1223189 839577 1223280 1223292 1223189 689078 108767 4368)) (by decide +kernel) rfl rfl)
    (leaf 770336 778528 (k:=13) (s:=(.st 1223292 1223189 839577 1223280 1223292 1223189 689078 108767 4368)) (z:=(.st 1236396 1236367 848466 1236380 1236396 1236367 695929 109913 4410)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 778528 786720 (k:=13) (s:=(.st 1236396 1236367 848466 1236380 1236396 1236367 695929 109913 4410)) (z:=(.st 857457 1249300 857457 1249300 1249297 1249259 702949 111100 4463)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 786720 794912 (k:=13) (s:=(.st 857457 1249300 857457 1249300 1249297 1249259 702949 111100 4463)) (z:=(.st 1262282 866394 866394 1262270 1262282 1262228 709969 112278 4507)) (by decide +kernel) rfl rfl)
    (leaf 794912 803104 (k:=13) (s:=(.st 1262282 866394 866394 1262270 1262282 1262228 709969 112278 4507)) (z:=(.st 1275288 717197 875283 1275285 1275288 1275263 717197 113439 4557)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 803104 811296 (k:=13) (s:=(.st 1275288 717197 875283 1275285 1275288 1275263 717197 113439 4557)) (z:=(.st 1288240 1288266 884238 1288240 1288266 1288232 724373 114614 4601)) (by decide +kernel) rfl rfl)
    (leaf 811296 819488 (k:=13) (s:=(.st 1288240 1288266 884238 1288240 1288266 1288232 724373 114614 4601)) (z:=(.st 1301293 893133 893133 1301290 1301293 1301278 731887 115763 4646)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 819488 827680 (k:=13) (s:=(.st 1301293 893133 893133 1301290 1301293 1301278 731887 115763 4646)) (z:=(.st 2 902016 902016 1314310 1314313 1314291 739258 116923 4693)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 827680 835872 (k:=13) (s:=(.st 2 902016 902016 1314310 1314313 1314291 739258 116923 4693)) (z:=(.st 1327340 1327337 910941 1327335 1327340 1327337 746668 118072 4739)) (by decide +kernel) rfl rfl)
    (leaf 835872 844064 (k:=13) (s:=(.st 1327340 1327337 910941 1327335 1327340 1327337 746668 118072 4739)) (z:=(.st 919812 1340420 919812 1340420 1340423 1340383 754052 119215 4781)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 844064 852256 (k:=13) (s:=(.st 919812 1340420 919812 1340420 1340423 1340383 754052 119215 4781)) (z:=(.st 1353408 1353396 928701 1353390 1353408 1353396 761644 120389 4822)) (by decide +kernel) rfl rfl)
    (leaf 852256 860448 (k:=13) (s:=(.st 1353408 1353396 928701 1353390 1353408 1353396 761644 120389 4822)) (z:=(.st 1366425 2 937617 1366425 1366428 1366376 769327 121532 4866)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 860448 868640 (k:=13) (s:=(.st 1366425 2 937617 1366425 1366428 1366376 769327 121532 4866)) (z:=(.st 946557 2 946557 1379410 1379413 1379356 776659 122700 4911)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 868640 876832 (k:=13) (s:=(.st 946557 2 946557 1379410 1379413 1379356 776659 122700 4911)) (z:=(.st 955536 1392447 955536 1392425 1392447 1392424 783562 123850 4955)) (by decide +kernel) rfl rfl)
    (leaf 876832 885024 (k:=13) (s:=(.st 955536 1392447 955536 1392425 1392447 1392424 783562 123850 4955)) (z:=(.st 964452 1405400 964452 1405400 1405397 1405404 791141 125012 5006)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 885024 893216 (k:=13) (s:=(.st 964452 1405400 964452 1405400 1405397 1405404 791141 125012 5006)) (z:=(.st 1418382 1418362 973347 1418370 1418382 1418362 798382 126182 5062)) (by decide +kernel) rfl rfl)
    (leaf 893216 901408 (k:=13) (s:=(.st 1418382 1418362 973347 1418370 1418382 1418362 798382 126182 5062)) (z:=(.st 1431380 1431381 982266 1431380 1431381 1431331 805597 127351 5108)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 901408 909600 (k:=13) (s:=(.st 1431380 1431381 982266 1431380 1431381 1431331 805597 127351 5108)) (z:=(.st 812747 2 991146 1444375 1444380 1444377 812747 128520 5159)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 909600 917792 (k:=13) (s:=(.st 812747 2 991146 1444375 1444380 1444377 812747 128520 5159)) (z:=(.st 1457421 1457420 1000053 1457420 1457421 1457368 819611 129691 5198)) (by decide +kernel) rfl rfl)
    (leaf 917792 925984 (k:=13) (s:=(.st 1457421 1457420 1000053 1457420 1457421 1457368 819611 129691 5198)) (z:=(.st 2 1470497 1008927 1470495 1470497 1470458 826774 130847 5238)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 925984 934176 (k:=13) (s:=(.st 2 1470497 1008927 1470495 1470497 1470458 826774 130847 5238)) (z:=(.st 2 1483570 1017816 1483570 1483587 1483449 834067 131996 5276)) (by decide +kernel) rfl rfl)
    (leaf 934176 942368 (k:=13) (s:=(.st 2 1483570 1017816 1483570 1483587 1483449 834067 131996 5276)) (z:=(.st 1496663 1026744 1026744 1496660 1496663 1496594 841373 133121 5326)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 942368 950560 (k:=13) (s:=(.st 1496663 1026744 1026744 1496660 1496663 1496594 841373 133121 5326)) (z:=(.st 1035654 1509618 1035654 1509655 1509648 1509618 848653 134283 5375)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 950560 958752 (k:=13) (s:=(.st 1035654 1509618 1035654 1509655 1509648 1509618 848653 134283 5375)) (z:=(.st 1522720 1522724 1044594 1522720 1522724 1522708 856063 135417 5418)) (by decide +kernel) rfl rfl)
    (leaf 958752 966944 (k:=13) (s:=(.st 1522720 1522724 1044594 1522720 1522724 1522708 856063 135417 5418)) (z:=(.st 2 1053537 1053537 1535720 1535730 1535677 863486 136565 5471)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 966944 975136 (k:=13) (s:=(.st 2 1053537 1053537 1535720 1535730 1535677 863486 136565 5471)) (z:=(.st 2 1062426 1062426 1548710 1548715 1548712 871078 137732 5512)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 975136 983328 (k:=13) (s:=(.st 2 1062426 1062426 1548710 1548715 1548712 871078 137732 5512)) (z:=(.st 1561703 1071402 1071402 1561700 1561693 1561703 878293 138881 5565)) (by decide +kernel) rfl rfl)
    (leaf 983328 991520 (k:=13) (s:=(.st 1561703 1071402 1071402 1561700 1561693 1561703 878293 138881 5565)) (z:=(.st 1574639 1080318 1080318 1574655 1574678 1574639 885898 140054 5609)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 991520 999712 (k:=13) (s:=(.st 1574639 1080318 1080318 1574655 1574678 1574639 885898 140054 5609)) (z:=(.st 1587691 1587674 1089321 1587690 1587691 1587674 892567 141210 5656)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 999712 999968 (k:=8) (s:=(.st 1587691 1587674 1089321 1587690 1587691 1587674 892567 141210 5656)) (z:=(.st 1588111 1588114 1089597 1588110 1588111 1588114 892853 141239 5657)) (by decide +kernel) rfl rfl)
    (leaf 999968 1000000 (k:=5) (s:=(.st 1588111 1588114 1089597 1588110 1588111 1588114 892853 141239 5657)) (z:=(.st 1089639 2 1089639 1588155 1588153 1588147 892879 141245 5657)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 1000000 1008192 (k:=13) (s:=(.st 1089639 2 1089639 1588155 1588153 1588147 892879 141245 5657)) (z:=(.st 1601259 1601270 1098549 1601270 1601264 1601259 900302 142366 5699)) (by decide +kernel) rfl rfl)
    (leaf 1008192 1016384 (k:=13) (s:=(.st 1601259 1601270 1098549 1601270 1601264 1601259 900302 142366 5699)) (z:=(.st 1107483 2 1107483 1614225 1614242 1614217 907868 143530 5748)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1016384 1024576 (k:=13) (s:=(.st 1107483 2 1107483 1614225 1614242 1614217 907868 143530 5748)) (z:=(.st 1627339 1627329 1116372 1627320 1627339 1627329 914966 144674 5788)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1024576 1032768 (k:=13) (s:=(.st 1627339 1627329 1116372 1627320 1627339 1627329 914966 144674 5788)) (z:=(.st 1640364 1640385 1125261 1640385 1640380 1640364 921869 145835 5836)) (by decide +kernel) rfl rfl)
    (leaf 1032768 1040960 (k:=13) (s:=(.st 1640364 1640385 1125261 1640385 1640380 1640364 921869 145835 5836)) (z:=(.st 1134213 1653445 1134213 1653445 1653449 1653432 929344 146967 5877)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1040960 1049152 (k:=13) (s:=(.st 1134213 1653445 1134213 1653445 1653449 1653432 929344 146967 5877)) (z:=(.st 1143201 1666470 1143201 1666470 1666469 1666412 936728 148102 5928)) (by decide +kernel) rfl rfl)
    (leaf 1049152 1057344 (k:=13) (s:=(.st 1143201 1666470 1143201 1666470 1666469 1666412 936728 148102 5928)) (z:=(.st 1679436 1679465 1152099 1679465 1679461 1679436 943982 149270 5975)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1057344 1065536 (k:=13) (s:=(.st 1679436 1679465 1152099 1679465 1679461 1679436 943982 149270 5975)) (z:=(.st 1692440 1692446 1161087 1692440 1692446 1692416 951418 150424 6021)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1065536 1081920 (k:=14) (s:=(.st 1692440 1692446 1161087 1692440 1692446 1692416 951418 150424 6021)) (z:=(.st 1718315 1718318 1179006 1718315 1718318 1718277 966446 152765 6115)) (by decide +kernel) rfl rfl)
    (leaf 1081920 1098304 (k:=14) (s:=(.st 1718315 1718318 1179006 1718315 1718318 1718277 966446 152765 6115)) (z:=(.st 1196754 1744480 1196754 1744480 1744470 1744457 981487 155046 6196)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 1098304 1114688 (k:=14) (s:=(.st 1196754 1744480 1196754 1744480 1744470 1744457 981487 155046 6196)) (z:=(.st 1214706 1770550 1214706 1770550 1770559 1770549 996164 157322 6282)) (by decide +kernel) rfl rfl)
    (leaf 1114688 1131072 (k:=14) (s:=(.st 1214706 1770550 1214706 1770550 1770559 1770549 996164 157322 6282)) (z:=(.st 1232592 1796543 1232592 1796495 1796543 1796443 1011608 159622 6382)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1131072 1147456 (k:=14) (s:=(.st 1232592 1796543 1232592 1796495 1796543 1796443 1011608 159622 6382)) (z:=(.st 1822469 1250472 1250472 1822470 1822478 1822469 1026688 161934 6476)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1147456 1163840 (k:=14) (s:=(.st 1822469 1250472 1250472 1822470 1822478 1822469 1026688 161934 6476)) (z:=(.st 1848469 2 1268307 1848440 1848469 1848407 1041482 164260 6573)) (by decide +kernel) rfl rfl)
    (leaf 1163840 1180224 (k:=14) (s:=(.st 1848469 2 1268307 1848440 1848469 1848407 1041482 164260 6573)) (z:=(.st 1286157 1874495 1286157 1874495 1874488 1874466 1055548 166588 6662)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1180224 1196608 (k:=14) (s:=(.st 1286157 1874495 1286157 1874495 1874488 1874466 1055548 166588 6662)) (z:=(.st 2 1304088 1304088 1900520 1900521 1900481 1069757 168892 6759)) (by decide +kernel) rfl rfl)
    (leaf 1196608 1212992 (k:=14) (s:=(.st 2 1304088 1304088 1900520 1900521 1900481 1069757 168892 6759)) (z:=(.st 1926610 1926573 1321926 1926600 1926610 1926573 1083706 171204 6854)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1212992 1229376 (k:=14) (s:=(.st 1926610 1926573 1321926 1926600 1926610 1926573 1083706 171204 6854)) (z:=(.st 1339731 1952620 1339731 1952620 1952615 1952522 1098851 173519 6946)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1229376 1245760 (k:=14) (s:=(.st 1339731 1952620 1339731 1952620 1952615 1952522 1098851 173519 6946)) (z:=(.st 2 1978690 1357563 1978690 1978683 1978669 1113242 175820 7041)) (by decide +kernel) rfl rfl)
    (leaf 1245760 1262144 (k:=14) (s:=(.st 2 1978690 1357563 1978690 1978683 1978669 1113242 175820 7041)) (z:=(.st 2004716 2004705 1375443 2004705 2004716 2004684 1127347 178142 7136)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 1262144 1278528 (k:=14) (s:=(.st 2004716 2004705 1375443 2004705 2004716 2004684 1127347 178142 7136)) (z:=(.st 1393386 2030760 1393386 2030760 2030756 2030688 1141166 180449 7235)) (by decide +kernel) rfl rfl)
    (leaf 1278528 1294912 (k:=14) (s:=(.st 1393386 2030760 1393386 2030760 2030756 2030688 1141166 180449 7235)) (z:=(.st 1411134 2056838 1411134 2056840 2056838 2056791 1155817 182748 7338)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1294912 1311296 (k:=14) (s:=(.st 1411134 2056838 1411134 2056840 2056838 2056791 1155817 182748 7338)) (z:=(.st 1428996 2082855 1428996 2082855 2082850 2082828 1170754 185062 7422)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1311296 1327680 (k:=14) (s:=(.st 1428996 2082855 1428996 2082855 2082850 2082828 1170754 185062 7422)) (z:=(.st 1446807 2 1446807 2108885 2108890 2108832 1185314 187383 7514)) (by decide +kernel) rfl rfl)
    (leaf 1327680 1344064 (k:=14) (s:=(.st 1446807 2 1446807 2108885 2108890 2108832 1185314 187383 7514)) (z:=(.st 1464642 2134910 1464642 2134910 2134909 2134869 1200082 189694 7610)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1344064 1360448 (k:=14) (s:=(.st 1464642 2134910 1464642 2134910 2134909 2134869 1200082 189694 7610)) (z:=(.st 1482489 2 1482489 2160880 2160893 2160862 1214902 192022 7699)) (by decide +kernel) rfl rfl)
    (leaf 1360448 1376832 (k:=14) (s:=(.st 1482489 2 1482489 2160880 2160893 2160862 1214902 192022 7699)) (z:=(.st 1500441 2 1500441 2186930 2186940 2186822 1229449 194318 7787)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1376832 1393216 (k:=14) (s:=(.st 1500441 2 1500441 2186930 2186940 2186822 1229449 194318 7787)) (z:=(.st 1518366 2212850 1518366 2212850 2212847 2212804 1244906 196635 7870)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1393216 1409600 (k:=14) (s:=(.st 1518366 2212850 1518366 2212850 2212847 2212804 1244906 196635 7870)) (z:=(.st 2238950 1536156 1536156 2238945 2238950 2238797 1259011 198949 7971)) (by decide +kernel) rfl rfl)
    (leaf 1409600 1425984 (k:=14) (s:=(.st 2238950 1536156 1536156 2238945 2238950 2238797 1259011 198949 7971)) (z:=(.st 2265011 1554066 1554066 2265010 2265011 2264977 1272778 201244 8074)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 1425984 1442368 (k:=14) (s:=(.st 2265011 1554066 1554066 2265010 2265011 2264977 1272778 201244 8074)) (z:=(.st 2291023 2291005 1571904 2291005 2291023 2291014 1287247 203561 8177)) (by decide +kernel) rfl rfl)
    (leaf 1442368 1458752 (k:=14) (s:=(.st 2291023 2291005 1571904 2291005 2291023 2291014 1287247 203561 8177)) (z:=(.st 2317073 1589739 1589739 2317070 2317063 2317073 1301521 205876 8270)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1458752 1475136 (k:=14) (s:=(.st 2317073 1589739 1589739 2317070 2317063 2317073 1301521 205876 8270)) (z:=(.st 2343130 2343124 1607454 2343130 2343124 2343121 1315327 208218 8375)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1475136 1491520 (k:=14) (s:=(.st 2343130 2343124 1607454 2343130 2343124 2343121 1315327 208218 8375)) (z:=(.st 2369240 1625298 1625298 2369240 2369241 2369224 1329497 210499 8484)) (by decide +kernel) rfl rfl)
    (leaf 1491520 1507904 (k:=14) (s:=(.st 2369240 1625298 1625298 2369240 2369241 2369224 1329497 210499 8484)) (z:=(.st 2395253 1643184 1643184 2395245 2395253 2395250 1343849 212818 8576)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1507904 1524288 (k:=14) (s:=(.st 2395253 1643184 1643184 2395245 2395253 2395250 1343849 212818 8576)) (z:=(.st 2 1661013 1661013 2421260 2421265 2421254 1358773 215132 8667)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1524288 1540672 (k:=14) (s:=(.st 2 1661013 1661013 2421260 2421265 2421254 1358773 215132 8667)) (z:=(.st 2 1678827 1678827 2447285 2447291 2447258 1373723 217444 8761)) (by decide +kernel) rfl rfl)
    (leaf 1540672 1557056 (k:=14) (s:=(.st 2 1678827 1678827 2447285 2447291 2447258 1373723 217444 8761)) (z:=(.st 2473365 2473361 1696647 2473365 2473366 2473361 1388153 219748 8855)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 1557056 1573440 (k:=14) (s:=(.st 2473365 2473361 1696647 2473365 2473366 2473361 1388153 219748 8855)) (z:=(.st 1402414 1 1714542 2499405 2499420 2499376 1402414 222056 8947)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1573440 1589824 (k:=14) (s:=(.st 1402414 1 1714542 2499405 2499420 2499376 1402414 222056 8947)) (z:=(.st 1732404 2525446 1732404 2525440 2525446 2525413 1417468 224352 9037)) (by decide +kernel) rfl rfl)
    (leaf 1589824 1606208 (k:=14) (s:=(.st 1732404 2525446 1732404 2525440 2525446 2525413 1417468 224352 9037)) (z:=(.st 2551390 2551402 1750293 2551390 2551402 2551373 1432028 226687 9131)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 1606208 1622592 (k:=14) (s:=(.st 2551390 2551402 1750293 2551390 2551402 2551373 1432028 226687 9131)) (z:=(.st 2577400 1768251 1768251 2577395 2577400 2577377 1446952 228969 9230)) (by decide +kernel) rfl rfl)
    (leaf 1622592 1638976 (k:=14) (s:=(.st 2577400 1768251 1768251 2577395 2577400 2577377 1446952 228969 9230)) (z:=(.st 2603445 2603447 1786119 2603445 2603447 2603403 1461616 231268 9324)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1638976 1655360 (k:=14) (s:=(.st 2603445 2603447 1786119 2603445 2603447 2603403 1461616 231268 9324)) (z:=(.st 1803972 2629417 1803972 2629420 2629417 2629407 1476098 233596 9424)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1655360 1671744 (k:=14) (s:=(.st 1803972 2629417 1803972 2629420 2629417 2629407 1476098 233596 9424)) (z:=(.st 2655405 2655401 1821846 2655405 2655401 2655389 1490593 235919 9520)) (by decide +kernel) rfl rfl)
    (leaf 1671744 1688128 (k:=14) (s:=(.st 2655405 2655401 1821846 2655405 2655401 2655389 1490593 235919 9520)) (z:=(.st 1839612 2681470 1839612 2681470 2681462 2681426 1505543 238230 9609)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1688128 1704512 (k:=14) (s:=(.st 1839612 2681470 1839612 2681470 2681462 2681426 1505543 238230 9609)) (z:=(.st 2707418 2707331 1857528 2707410 2707418 2707331 1519856 240567 9707)) (by decide +kernel) rfl rfl)
    (leaf 1704512 1720896 (k:=14) (s:=(.st 2707418 2707331 1857528 2707410 2707418 2707331 1519856 240567 9707)) (z:=(.st 1875393 2 1875393 2733415 2733416 2733401 1534481 242878 9804)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1720896 1737280 (k:=14) (s:=(.st 1875393 2 1875393 2733415 2733416 2733401 1534481 242878 9804)) (z:=(.st 2 2759410 1893219 2759410 2759400 2759394 1549444 245198 9897)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1737280 1753664 (k:=14) (s:=(.st 2 2759410 1893219 2759410 2759400 2759394 1549444 245198 9897)) (z:=(.st 2785530 2785538 1911069 2785530 2785538 2785508 1563874 247479 9988)) (by decide +kernel) rfl rfl)
    (leaf 1753664 1770048 (k:=14) (s:=(.st 2785530 2785538 1911069 2785530 2785538 2785508 1563874 247479 9988)) (z:=(.st 1928874 2811605 1928874 2811605 2811613 2811567 1578356 249791 10078)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 1770048 1786432 (k:=14) (s:=(.st 1928874 2811605 1928874 2811605 2811613 2811567 1578356 249791 10078)) (z:=(.st 2837667 2837637 1946754 2837650 2837667 2837637 1592669 252087 10181)) (by decide +kernel) rfl rfl)
    (leaf 1786432 1802816 (k:=14) (s:=(.st 2837667 2837637 1946754 2837650 2837667 2837637 1592669 252087 10181)) (z:=(.st 1964577 2863625 1964577 2863625 2863637 2863619 1607294 254422 10277)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1802816 1819200 (k:=14) (s:=(.st 1964577 2863625 1964577 2863625 2863637 2863619 1607294 254422 10277)) (z:=(.st 2889760 1982406 1982406 2889760 2889768 2889744 1621672 256705 10372)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1819200 1835584 (k:=14) (s:=(.st 2889760 1982406 1982406 2889760 2889768 2889744 1621672 256705 10372)) (z:=(.st 2915801 2000226 2000226 2915800 2915801 2915748 1636622 259007 10469)) (by decide +kernel) rfl rfl)
    (leaf 1835584 1851968 (k:=14) (s:=(.st 2915801 2000226 2000226 2915800 2915801 2915748 1636622 259007 10469)) (z:=(.st 2018133 2941720 2018133 2941720 2941715 2941576 1651429 261344 10567)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1851968 1868352 (k:=14) (s:=(.st 2018133 2941720 2018133 2941720 2941715 2941576 1651429 261344 10567)) (z:=(.st 2035896 2967776 2035896 2967770 2967776 2967767 1665976 263655 10662)) (by decide +kernel) rfl rfl)
    (leaf 1868352 1884736 (k:=14) (s:=(.st 2035896 2967776 2035896 2967770 2967776 2967767 1665976 263655 10662)) (z:=(.st 2993835 2 2053701 2993835 2993837 2993826 1680419 265971 10754)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1884736 1901120 (k:=14) (s:=(.st 2993835 2 2053701 2993835 2993837 2993826 1680419 265971 10754)) (z:=(.st 3019772 2071623 2071623 3019760 3019772 3019764 1694641 268306 10857)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1901120 1917504 (k:=14) (s:=(.st 3019772 2071623 2071623 3019760 3019772 3019764 1694641 268306 10857)) (z:=(.st 3045819 3045779 2089449 3045810 3045819 3045779 1709201 270627 10942)) (by decide +kernel) rfl rfl)
    (leaf 1917504 1933888 (k:=14) (s:=(.st 3045819 3045779 2089449 3045810 3045819 3045779 1709201 270627 10942)) (z:=(.st 3071755 2 2107293 3071755 3071754 3071673 1724164 272967 11034)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 1933888 1950272 (k:=14) (s:=(.st 3071755 2 2107293 3071755 3071754 3071673 1724164 272967 11034)) (z:=(.st 2125182 3097752 2125182 3097750 3097752 3097732 1738087 275290 11139)) (by decide +kernel) rfl rfl)
    (leaf 1950272 1966656 (k:=14) (s:=(.st 2125182 3097752 2125182 3097750 3097752 3097732 1738087 275290 11139)) (z:=(.st 3123799 2143041 2143041 3123795 3123799 3123791 1752452 277596 11235)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1966656 1983040 (k:=14) (s:=(.st 3123799 2143041 2143041 3123795 3123799 3123791 1752452 277596 11235)) (z:=(.st 3149820 3149832 2160891 3149820 3149832 3149773 1767077 279920 11318)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1983040 1999424 (k:=14) (s:=(.st 3149820 3149832 2160891 3149820 3149832 3149773 1767077 279920 11318)) (z:=(.st 3175832 3175845 2178756 3175845 3175851 3175832 1782443 282196 11421)) (by decide +kernel) rfl rfl)
    (leaf 1999424 1999936 (k:=9) (s:=(.st 3175832 3175845 2178756 3175845 3175851 3175832 1782443 282196 11421)) (z:=(.st 2 3176677 2179323 3176655 3176677 3176591 1782937 282267 11424)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1999936 2000000 (k:=6) (s:=(.st 2 3176677 2179323 3176655 3176677 3176591 1782937 282267 11424)) (z:=(.st 3176679 2 2179389 3176760 3176775 3176679 1782989 282276 11424)) (by decide +kernel) rfl rfl)
    (leaf 2000000 2016384 (k:=14) (s:=(.st 3176679 2 2179389 3176760 3176775 3176679 1782989 282276 11424)) (z:=(.st 2 3202759 2197266 3202755 3202759 3202749 1797601 284589 11522)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2016384 2032768 (k:=14) (s:=(.st 2 3202759 2197266 3202755 3202759 3202749 1797601 284589 11522)) (z:=(.st 3228770 3228785 2215203 3228770 3228785 3228753 1812577 286874 11614)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2032768 2049152 (k:=14) (s:=(.st 3228770 3228785 2215203 3228770 3228785 3228753 1812577 286874 11614)) (z:=(.st 3254797 2233101 2233101 3254800 3254797 3254768 1827293 289171 11714)) (by decide +kernel) rfl rfl)
    (leaf 2049152 2065536 (k:=14) (s:=(.st 3254797 2233101 2233101 3254800 3254797 3254768 1827293 289171 11714)) (z:=(.st 3280735 2 2250951 3280735 3280732 3280717 1841632 291522 11810)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 2065536 2081920 (k:=14) (s:=(.st 3280735 2 2250951 3280735 3280732 3280717 1841632 291522 11810)) (z:=(.st 3306670 3306667 2268747 3306670 3306667 3306666 1856413 293874 11902)) (by decide +kernel) rfl rfl)
    (leaf 2081920 2098304 (k:=14) (s:=(.st 3306670 3306667 2268747 3306670 3306667 3306666 1856413 293874 11902)) (z:=(.st 2286624 3332742 2286624 3332720 3332742 3332692 1870531 296189 11991)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2098304 2114688 (k:=14) (s:=(.st 2286624 3332742 2286624 3332720 3332742 3332692 1870531 296189 11991)) (z:=(.st 3358828 3358870 2304387 3358870 3358866 3358828 1884649 298489 12090)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2114688 2131072 (k:=14) (s:=(.st 3358828 3358870 2304387 3358870 3358866 3358828 1884649 298489 12090)) (z:=(.st 2322246 3384865 2322246 3384865 3384864 3384832 1899287 300810 12182)) (by decide +kernel) rfl rfl)
    (leaf 2131072 2163840 (k:=15) (s:=(.st 2322246 3384865 2322246 3384865 3384864 3384832 1899287 300810 12182)) (z:=(.st 3436972 2357853 2357853 3436960 3436972 3436906 1927939 305449 12376)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 2163840 2196608 (k:=15) (s:=(.st 3436972 2357853 2357853 3436960 3436972 3436906 1927939 305449 12376)) (z:=(.st 3489025 1957982 2393514 3489025 3489024 3489013 1957982 310041 12570)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2196608 2229376 (k:=15) (s:=(.st 3489025 1957982 2393514 3489025 3489024 3489013 1957982 310041 12570)) (z:=(.st 2429157 2 2429157 3541015 3541020 3541010 1987193 314699 12760)) (by decide +kernel) rfl rfl)
    (leaf 2229376 2262144 (k:=15) (s:=(.st 2429157 2 2429157 3541015 3541020 3541010 1987193 314699 12760)) (z:=(.st 3593007 2 2464842 3593065 3593058 3593007 2017093 319317 12940)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 2262144 2294912 (k:=15) (s:=(.st 3593007 2 2464842 3593065 3593058 3593007 2017093 319317 12940)) (z:=(.st 3645201 2 2500488 3645185 3645201 3645147 2045849 323936 13129)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2294912 2327680 (k:=15) (s:=(.st 3645201 2 2500488 3645185 3645201 3645147 2045849 323936 13129)) (z:=(.st 3697170 3697166 2536146 3697170 3697169 3697166 2074826 328590 13329)) (by decide +kernel) rfl rfl)
    (leaf 2327680 2360448 (k:=15) (s:=(.st 3697170 3697166 2536146 3697170 3697169 3697166 2074826 328590 13329)) (z:=(.st 3749185 2571783 2571783 3749185 3749193 3749163 2104778 333205 13528)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 2360448 2393216 (k:=15) (s:=(.st 3749185 2571783 2571783 3749185 3749193 3749163 2104778 333205 13528)) (z:=(.st 3801215 2607537 2607537 3801215 3801210 3801171 2133742 337839 13715)) (by decide +kernel) rfl rfl)
    (leaf 2393216 2425984 (k:=15) (s:=(.st 3801215 2607537 2607537 3801215 3801210 3801171 2133742 337839 13715)) (z:=(.st 3853145 3853157 2643252 3853145 3853157 3853113 2163551 342485 13901)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2425984 2458752 (k:=15) (s:=(.st 3853145 3853157 2643252 3853145 3853157 3853113 2163551 342485 13901)) (z:=(.st 3905260 3905265 2678922 3905260 3905265 3905231 2192294 347107 14090)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2458752 2491520 (k:=15) (s:=(.st 3905260 3905265 2678922 3905260 3905265 3905231 2192294 347107 14090)) (z:=(.st 3957420 3957422 2714694 3957420 3957422 3957404 2220829 351698 14279)) (by decide +kernel) rfl rfl)
    (leaf 2491520 2524288 (k:=15) (s:=(.st 3957420 3957422 2714694 3957420 3957422 3957404 2220829 351698 14279)) (z:=(.st 4009423 4009440 2750532 4009440 4009446 4009423 2249468 356323 14465)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 2524288 2557056 (k:=15) (s:=(.st 4009423 4009440 2750532 4009440 4009446 4009423 2249468 356323 14465)) (z:=(.st 4061430 4061428 2786241 4061430 4061428 4061387 2278471 360981 14651)) (by decide +kernel) rfl rfl)
    (leaf 2557056 2589824 (k:=15) (s:=(.st 4061430 4061428 2786241 4061430 4061428 4061387 2278471 360981 14651)) (z:=(.st 2 4113575 2822079 4113575 4113585 4113538 2307188 365555 14839)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2589824 2622592 (k:=15) (s:=(.st 2 4113575 2822079 4113575 4113585 4113538 2307188 365555 14839)) (z:=(.st 4165595 2857758 2857758 4165575 4165595 4165568 2336386 370204 15023)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2622592 2655360 (k:=15) (s:=(.st 4165595 2857758 2857758 4165575 4165595 4165568 2336386 370204 15023)) (z:=(.st 4217790 4217787 2893329 4217790 4217787 4217774 2365493 374803 15207)) (by decide +kernel) rfl rfl)
    (leaf 2655360 2688128 (k:=15) (s:=(.st 4217790 4217787 2893329 4217790 4217787 4217774 2365493 374803 15207)) (z:=(.st 2 2928999 2928999 4269745 4269741 4269694 2395289 379458 15389)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 2688128 2720896 (k:=15) (s:=(.st 2 2928999 2928999 4269745 4269741 4269694 2395289 379458 15389)) (z:=(.st 4321720 4321723 2964708 4321720 4321723 4321713 2425072 384095 15571)) (by decide +kernel) rfl rfl)
    (leaf 2720896 2753664 (k:=15) (s:=(.st 4321720 4321723 2964708 4321720 4321723 4321713 2425072 384095 15571)) (z:=(.st 3000534 4373735 3000534 4373735 4373733 4373743 2454751 388699 15750)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2753664 2786432 (k:=15) (s:=(.st 3000534 4373735 3000534 4373735 4373733 4373743 2454751 388699 15750)) (z:=(.st 2 3036102 3036102 4425845 4425841 4425784 2483182 393346 15951)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2786432 2819200 (k:=15) (s:=(.st 2 3036102 3036102 4425845 4425841 4425784 2483182 393346 15951)) (z:=(.st 4477995 4477998 3071781 4477995 4477998 4477968 2512198 397961 16119)) (by decide +kernel) rfl rfl)
    (leaf 2819200 2851968 (k:=15) (s:=(.st 4477995 4477998 3071781 4477995 4477998 4477968 2512198 397961 16119)) (z:=(.st 2 3107352 3107352 4529970 4529980 4529943 2541838 402600 16334)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 2851968 2884736 (k:=15) (s:=(.st 2 3107352 3107352 4529970 4529980 4529943 2541838 402600 16334)) (z:=(.st 4582116 4582115 3143004 4582115 4582109 4582116 2569814 407244 16514)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2884736 2917504 (k:=15) (s:=(.st 4582116 4582115 3143004 4582115 4582109 4582116 2569814 407244 16514)) (z:=(.st 2 3178836 3178836 4634155 4634154 4634157 2598466 411854 16714)) (by decide +kernel) rfl rfl)
    (leaf 2917504 2950272 (k:=15) (s:=(.st 2 3178836 3178836 4634155 4634154 4634157 2598466 411854 16714)) (z:=(.st 4686269 3214644 3214644 4686230 4686269 4686242 2628028 416445 16887)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 2950272 2983040 (k:=15) (s:=(.st 4686269 3214644 3214644 4686230 4686269 4686242 2628028 416445 16887)) (z:=(.st 3250284 4738345 3250284 4738345 4738349 4738327 2656576 421075 17085)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2983040 3015808 (k:=15) (s:=(.st 3250284 4738345 3250284 4738345 4738349 4738327 2656576 421075 17085)) (z:=(.st 4790445 4790450 3285918 4790445 4790450 4790423 2685644 425703 17269)) (by decide +kernel) rfl rfl)
    (leaf 3015808 3048576 (k:=15) (s:=(.st 4790445 4790450 3285918 4790445 4790450 4790423 2685644 425703 17269)) (z:=(.st 4842563 4842570 3321498 4842570 4842565 4842563 2714933 430309 17470)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 3048576 3081344 (k:=15) (s:=(.st 4842563 4842570 3321498 4842570 4842565 4842563 2714933 430309 17470)) (z:=(.st 4894764 4894747 3357246 4894760 4894764 4894747 2744092 434882 17649)) (by decide +kernel) rfl rfl)
    (leaf 3081344 3114112 (k:=15) (s:=(.st 4894764 4894747 3357246 4894760 4894764 4894747 2744092 434882 17649)) (z:=(.st 2 4946830 3392757 4946830 4946823 4946821 2773381 439530 17843)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3114112 3146880 (k:=15) (s:=(.st 2 4946830 3392757 4946830 4946823 4946821 2773381 439530 17843)) (z:=(.st 4998851 3428442 3428442 4998870 4998868 4998851 2803411 444146 18022)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3146880 3179648 (k:=15) (s:=(.st 4998851 3428442 3428442 4998870 4998868 4998851 2803411 444146 18022)) (z:=(.st 3464001 5050925 3464001 5050925 5050934 5050859 2833844 448739 18231)) (by decide +kernel) rfl rfl)
    (leaf 3179648 3212416 (k:=15) (s:=(.st 3464001 5050925 3464001 5050925 5050934 5050859 2833844 448739 18231)) (z:=(.st 5102940 5102937 3499593 5102940 5102937 5102933 2863627 453393 18404)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3212416 3245184 (k:=15) (s:=(.st 5102940 5102937 3499593 5102940 5102937 5102933 2863627 453393 18404)) (z:=(.st 2 5155030 3535299 5155030 5155031 5155029 2892266 458002 18607)) (by decide +kernel) rfl rfl)
    (leaf 3245184 3277952 (k:=15) (s:=(.st 2 5155030 3535299 5155030 5155031 5155029 2892266 458002 18607)) (z:=(.st 5206980 5206992 3570999 5206980 5206992 5206949 2921386 462671 18793)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3277952 3310720 (k:=15) (s:=(.st 5206980 5206992 3570999 5206980 5206992 5206949 2921386 462671 18793)) (z:=(.st 3606648 5259080 3606648 5259080 5259079 5259089 2950597 467298 18970)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3310720 3343488 (k:=15) (s:=(.st 3606648 5259080 3606648 5259080 5259079 5259089 2950597 467298 18970)) (z:=(.st 5311030 5311026 3642402 5311030 5311026 5310976 2979392 471970 19154)) (by decide +kernel) rfl rfl)
    (leaf 3343488 3376256 (k:=15) (s:=(.st 5311030 5311026 3642402 5311030 5311026 5310976 2979392 471970 19154)) (z:=(.st 5362931 3678153 3678153 5362930 5362931 5362918 3009019 476626 19342)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3376256 3409024 (k:=15) (s:=(.st 5362931 3678153 3678153 5362930 5362931 5362918 3009019 476626 19342)) (z:=(.st 3713907 5414969 3713907 5414960 5414969 5414937 3037723 481257 19534)) (by decide +kernel) rfl rfl)
    (leaf 3409024 3441792 (k:=15) (s:=(.st 3713907 5414969 3713907 5414960 5414969 5414937 3037723 481257 19534)) (z:=(.st 5467021 3749628 3749628 5467010 5467021 5467011 3066661 485881 19726)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3441792 3458176 (k:=14) (s:=(.st 5467021 3749628 3749628 5467010 5467021 5467011 3066661 485881 19726)) (z:=(.st 3767487 5493012 3767487 5493010 5493012 5492883 3081611 488201 19818)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3458176 3459200 (k:=10) (s:=(.st 3767487 5493012 3767487 5493010 5493012 5492883 3081611 488201 19818)) (z:=(.st 5494577 3082573 3768588 5494650 5494636 5494577 3082573 488341 19824)) (by decide +kernel) rfl rfl)
    (leaf 3459200 3459712 (k:=9) (s:=(.st 5494577 3082573 3768588 5494650 5494636 5494577 3082573 488341 19824)) (z:=(.st 3769134 5495450 3769134 5495450 5495455 5495446 3083041 488416 19825)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3459712 3459840 (k:=7) (s:=(.st 3769134 5495450 3769134 5495450 5495455 5495446 3083041 488416 19825)) (z:=(.st 3769272 5495650 3769272 5495650 5495651 5495622 3083119 488436 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459840 3459904 (k:=6) (s:=(.st 3769272 5495650 3769272 5495650 5495651 5495622 3083119 488436 19827)) (z:=(.st 5495763 5495743 3769341 5495750 5495763 5495743 3083132 488445 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459904 3459936 (k:=5) (s:=(.st 5495763 5495743 3769341 5495750 5495763 5495743 3083132 488445 19827)) (z:=(.st 2 5495810 3769377 5495810 5495805 5495787 3083158 488450 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3459936 3459952 (k:=4) (s:=(.st 2 5495810 3769377 5495810 5495805 5495787 3083158 488450 19827)) (z:=(.st 3769398 5495835 3769398 5495835 5495833 5495809 3083197 488451 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459952 3459960 (k:=3) (s:=(.st 3769398 5495835 3769398 5495835 5495833 5495809 3083197 488451 19827)) (z:=(.st 5495847 5495850 3769404 5495850 5495847 5495831 3083197 488452 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459960 3459964 (k:=2) (s:=(.st 5495847 5495850 3769404 5495850 5495847 5495831 3083197 488452 19827)) (z:=(.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827)) (by decide +kernel) rfl rfl)))))))))))
end Replay

open Replay

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a363594_R1.H2 := by
  rintro A M T S ⟨hT, hS⟩
  let f : R → A := fun | .st a b c d e g h i j => M a b c d e g h i j
  have map (x : R) : T (f x) = f (step x) := by
    cases x with
    | st a b c d e g h i j =>
      rw [step_eq]
      simp only [apply_ite f]
      exact hT a b c d e g h i j
  have ok (n : ℕ) (x : R) : S n (f x) = Safe n x := by
    cases x with
    | st a b c d e g h i j => exact hS n a b c d e g h i j
  have transfer {n m : ℕ} {x y : R} (h : Span n m x y) :
      T^[m-n] (f x) = f y ∧ ∀ j, n+j ≤ m → S (n+j) (T^[j] (f x)) := by
    have it (j : ℕ) : T^[j] (f x) = f (step^[j] x) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map]
    refine ⟨by rw [it, h.eq], ?_⟩
    intro j hj
    rw [it, ok]
    have hs := h.safe (n+j) (by omega) hj
    rw [Nat.add_sub_cancel_left] at hs
    exact hs
  have result := transfer chunk
  dsimp only [f] at result
  exact result
