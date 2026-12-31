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
theorem chunk : Span 3459964 7261082 (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) (.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649) := by
  exact (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 3459964 3459965 (k:=0) (s:=(.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827)) (z:=(.st 5495855 2 3769407 5495855 5495854 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459965 3459966 (k:=0) (s:=(.st 5495855 2 3769407 5495855 5495854 5495842 3083197 488453 19827)) (z:=(.st 2 3769413 3769413 5495855 5495854 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459966 3459967 (k:=0) (s:=(.st 2 3769413 3769413 5495855 5495854 5495842 3083197 488453 19827)) (z:=(.st 3769413 5495860 3769413 5495860 5495854 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459967 3459968 (k:=0) (s:=(.st 3769413 5495860 3769413 5495860 5495854 5495842 3083197 488453 19827)) (z:=(.st 5495860 5495861 3769413 5495860 5495861 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 3459968 3459969 (k:=0) (s:=(.st 5495860 5495861 3769413 5495860 5495861 5495842 3083197 488453 19827)) (z:=(.st 5495861 3769419 3769419 5495860 5495861 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459969 3459970 (k:=0) (s:=(.st 5495861 3769419 3769419 5495860 5495861 5495842 3083197 488453 19827)) (z:=(.st 3769419 2 3769419 5495860 5495861 5495842 3083197 488454 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459970 3459971 (k:=0) (s:=(.st 3769419 2 3769419 5495860 5495861 5495842 3083197 488454 19827)) (z:=(.st 2 5495865 3769419 5495865 5495861 5495842 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459971 3459972 (k:=0) (s:=(.st 2 5495865 3769419 5495865 5495861 5495842 3083197 488454 19827)) (z:=(.st 5495865 5495868 3769419 5495865 5495868 5495842 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459972 3459973 (k:=0) (s:=(.st 5495865 5495868 3769419 5495865 5495868 5495842 3083197 488454 19827)) (z:=(.st 5495868 5495853 3769419 5495865 5495868 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3459973 3459974 (k:=0) (s:=(.st 5495868 5495853 3769419 5495865 5495868 5495853 3083197 488454 19827)) (z:=(.st 5495853 5495870 3769419 5495870 5495868 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459974 3459975 (k:=0) (s:=(.st 5495853 5495870 3769419 5495870 5495868 5495853 3083197 488454 19827)) (z:=(.st 5495870 5495875 3769419 5495870 5495875 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459975 3459976 (k:=0) (s:=(.st 5495870 5495875 3769419 5495870 5495875 5495853 3083197 488454 19827)) (z:=(.st 5495875 3769422 3769422 5495870 5495875 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459976 3459977 (k:=0) (s:=(.st 5495875 3769422 3769422 5495870 5495875 5495853 3083197 488454 19827)) (z:=(.st 3769422 3083236 3769422 5495870 5495875 5495853 3083236 488454 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 3459977 3459978 (k:=0) (s:=(.st 3769422 3083236 3769422 5495870 5495875 5495853 3083236 488454 19827)) (z:=(.st 3083236 5495880 3769422 5495880 5495875 5495853 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459978 3459979 (k:=0) (s:=(.st 3083236 5495880 3769422 5495880 5495875 5495853 3083236 488454 19827)) (z:=(.st 5495880 5495882 3769422 5495880 5495882 5495853 3083236 488454 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459979 3459980 (k:=0) (s:=(.st 5495880 5495882 3769422 5495880 5495882 5495853 3083236 488454 19827)) (z:=(.st 5495882 5495864 3769422 5495880 5495882 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459980 3459981 (k:=0) (s:=(.st 5495882 5495864 3769422 5495880 5495882 5495864 3083236 488454 19827)) (z:=(.st 5495864 3769428 3769428 5495880 5495882 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459981 3459982 (k:=0) (s:=(.st 5495864 3769428 3769428 5495880 5495882 5495864 3083236 488454 19827)) (z:=(.st 3769428 5495885 3769428 5495885 5495882 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 3459982 3459983 (k:=0) (s:=(.st 3769428 5495885 3769428 5495885 5495882 5495864 3083236 488454 19827)) (z:=(.st 5495885 5495889 3769428 5495885 5495889 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459983 3459984 (k:=0) (s:=(.st 5495885 5495889 3769428 5495885 5495889 5495864 3083236 488454 19827)) (z:=(.st 5495889 2 3769428 5495885 5495889 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459984 3459985 (k:=0) (s:=(.st 5495889 2 3769428 5495885 5495889 5495864 3083236 488455 19827)) (z:=(.st 2 5495890 3769428 5495890 5495889 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459985 3459986 (k:=0) (s:=(.st 2 5495890 3769428 5495890 5495889 5495864 3083236 488455 19827)) (z:=(.st 5495890 3769431 3769431 5495890 5495889 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 3459986 3459987 (k:=0) (s:=(.st 5495890 3769431 3769431 5495890 5495889 5495864 3083236 488455 19827)) (z:=(.st 3769431 5495896 3769431 5495890 5495896 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459987 3459988 (k:=0) (s:=(.st 3769431 5495896 3769431 5495890 5495896 5495864 3083236 488455 19827)) (z:=(.st 5495896 5495895 3769431 5495895 5495896 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459988 3459989 (k:=0) (s:=(.st 5495896 5495895 3769431 5495895 5495896 5495864 3083236 488455 19827)) (z:=(.st 5495895 5495886 3769431 5495895 5495896 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459989 3459990 (k:=0) (s:=(.st 5495895 5495886 3769431 5495895 5495896 5495886 3083236 488455 19827)) (z:=(.st 5495886 5495903 3769431 5495895 5495903 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459990 3459991 (k:=0) (s:=(.st 5495886 5495903 3769431 5495895 5495903 5495886 3083236 488455 19827)) (z:=(.st 5495903 5495900 3769431 5495900 5495903 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3459991 3459992 (k:=0) (s:=(.st 5495903 5495900 3769431 5495900 5495903 5495886 3083236 488455 19827)) (z:=(.st 5495900 3769434 3769434 5495900 5495903 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459992 3459993 (k:=0) (s:=(.st 5495900 3769434 3769434 5495900 5495903 5495886 3083236 488455 19827)) (z:=(.st 3769434 5495910 3769434 5495900 5495910 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459993 3459994 (k:=0) (s:=(.st 3769434 5495910 3769434 5495900 5495910 5495886 3083236 488455 19827)) (z:=(.st 5495910 5495897 3769434 5495900 5495910 5495897 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459994 3492762 (k:=15) (s:=(.st 5495910 5495897 3769434 5495900 5495910 5495897 3083236 488455 19827)) (z:=(.st 2 5548140 3805194 5548140 5548137 5548059 3111719 493022 20019)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 3492762 3525530 (k:=15) (s:=(.st 2 5548140 3805194 5548140 5548137 5548059 3111719 493022 20019)) (z:=(.st 3840792 5600185 3840792 5600185 5600182 5600122 3140696 497675 20209)) (by decide +kernel) rfl rfl)
    (leaf 3525530 3558298 (k:=15) (s:=(.st 3840792 5600185 3840792 5600185 5600182 5600122 3140696 497675 20209)) (z:=(.st 5652304 3876669 3876669 5652300 5652304 5652284 3169114 502272 20385)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3558298 3591066 (k:=15) (s:=(.st 5652304 3876669 3876669 5652300 5652304 5652284 3169114 502272 20385)) (z:=(.st 5704490 5704489 3912372 5704490 5704489 5704457 3197974 506880 20549)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3591066 3623834 (k:=15) (s:=(.st 5704490 5704489 3912372 5704490 5704489 5704457 3197974 506880 20549)) (z:=(.st 3948108 5756583 3948108 5756575 5756583 5756487 3227458 511492 20723)) (by decide +kernel) rfl rfl)
    (leaf 3623834 3656602 (k:=15) (s:=(.st 3948108 5756583 3948108 5756575 5756583 5756487 3227458 511492 20723)) (z:=(.st 2 3983796 3983796 5808655 5808656 5808638 3256916 516086 20922)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 3656602 3689370 (k:=15) (s:=(.st 2 3983796 3983796 5808655 5808656 5808638 3256916 516086 20922)) (z:=(.st 2 4019382 4019382 5860755 5860757 5860756 3285971 520716 21115)) (by decide +kernel) rfl rfl)
    (leaf 3689370 3722138 (k:=15) (s:=(.st 2 4019382 4019382 5860755 5860757 5860756 3285971 520716 21115)) (z:=(.st 5912704 5912700 4055256 5912700 5912704 5912632 3315793 525342 21289)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3722138 3754906 (k:=15) (s:=(.st 5912704 5912700 4055256 5912700 5912704 5912632 3315793 525342 21289)) (z:=(.st 5964690 5964693 4090962 5964690 5964693 5964673 3345316 529965 21486)) (by decide +kernel) rfl rfl)
    (leaf 3754906 3787674 (k:=15) (s:=(.st 5964690 5964693 4090962 5964690 5964693 5964673 3345316 529965 21486)) (z:=(.st 6016745 6016692 4126659 6016740 6016745 6016692 3375853 534552 21671)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 3787674 3820442 (k:=15) (s:=(.st 6016745 6016692 4126659 6016740 6016745 6016692 3375853 534552 21671)) (z:=(.st 6068727 6068725 4162446 6068725 6068727 6068689 3405064 539176 21867)) (by decide +kernel) rfl rfl)
    (leaf 3820442 3853210 (k:=15) (s:=(.st 6068727 6068725 4162446 6068725 6068727 6068689 3405064 539176 21867)) (z:=(.st 4198182 6120940 4198182 6120925 6120940 6120873 3433586 543753 22058)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3853210 3885978 (k:=15) (s:=(.st 4198182 6120940 4198182 6120925 6120940 6120873 3433586 543753 22058)) (z:=(.st 4233804 6172850 4233804 6172850 6172859 6172639 3463876 548405 22260)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3885978 3918746 (k:=15) (s:=(.st 4233804 6172850 4233804 6172850 6172859 6172639 3463876 548405 22260)) (z:=(.st 2 6225002 4269558 6224985 6225002 6224889 3493139 552970 22454)) (by decide +kernel) rfl rfl)
    (leaf 3918746 3951514 (k:=15) (s:=(.st 2 6225002 4269558 6224985 6225002 6224889 3493139 552970 22454)) (z:=(.st 6277026 6277007 4305204 6277000 6277026 6277007 3522493 557609 22640)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3951514 3984282 (k:=15) (s:=(.st 6277026 6277007 4305204 6277000 6277026 6277007 3522493 557609 22640)) (z:=(.st 6329057 2 4340883 6329055 6329057 6329037 3551132 562255 22834)) (by decide +kernel) rfl rfl)
    (leaf 3984282 4017050 (k:=15) (s:=(.st 6329057 2 4340883 6329055 6329057 6329037 3551132 562255 22834)) (z:=(.st 2 6381070 4376469 6381070 6381081 6381034 3580811 566893 23029)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4017050 4049818 (k:=15) (s:=(.st 2 6381070 4376469 6381070 6381081 6381034 3580811 566893 23029)) (z:=(.st 6433063 4412154 4412154 6433040 6433063 6433053 3609658 571554 23220)) (by decide +kernel) rfl rfl)
    (leaf 4049818 4082586 (k:=15) (s:=(.st 6433063 4412154 4412154 6433040 6433063 6433053 3609658 571554 23220)) (z:=(.st 4447776 6485230 4447776 6485230 6485227 6485182 3639389 576138 23404)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 4082586 4115354 (k:=15) (s:=(.st 4447776 6485230 4447776 6485230 6485227 6485182 3639389 576138 23404)) (z:=(.st 6537440 4483368 4483368 6537420 6537440 6537388 3667729 580766 23582)) (by decide +kernel) rfl rfl)
    (leaf 4115354 4148122 (k:=15) (s:=(.st 6537440 4483368 4483368 6537420 6537440 6537388 3667729 580766 23582)) (z:=(.st 6589394 4519149 4519149 6589375 6589394 6589341 3696797 585398 23785)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4148122 4180890 (k:=15) (s:=(.st 6589394 4519149 4519149 6589375 6589394 6589341 3696797 585398 23785)) (z:=(.st 4554861 2 4554861 6641305 6641306 6641283 3726034 590078 23962)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4180890 4213658 (k:=15) (s:=(.st 4554861 2 4554861 6641305 6641306 6641283 3726034 590078 23962)) (z:=(.st 6693475 4590588 4590588 6693475 6693477 6693478 3754582 594668 24156)) (by decide +kernel) rfl rfl)
    (leaf 4213658 4246426 (k:=15) (s:=(.st 6693475 4590588 4590588 6693475 6693477 6693478 3754582 594668 24156)) (z:=(.st 6745697 2 4626186 6745695 6745697 6745673 3783338 599258 24351)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 4246426 4279194 (k:=15) (s:=(.st 6745697 2 4626186 6745695 6745697 6745673 3783338 599258 24351)) (z:=(.st 4661886 6797680 4661886 6797680 6797672 6797648 3812692 603894 24551)) (by decide +kernel) rfl rfl)
    (leaf 4279194 4311962 (k:=15) (s:=(.st 4661886 6797680 4661886 6797680 6797672 6797648 3812692 603894 24551)) (z:=(.st 6849752 6849755 4697622 6849750 6849752 6849755 3841448 608514 24738)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4311962 4344730 (k:=15) (s:=(.st 6849752 6849755 4697622 6849750 6849752 6849755 3841448 608514 24738)) (z:=(.st 6901928 6901935 4733259 6901935 6901923 6901928 3870659 613098 24931)) (by decide +kernel) rfl rfl)
    (leaf 4344730 4377498 (k:=15) (s:=(.st 6901928 6901935 4733259 6901935 6901923 6901928 3870659 613098 24931)) (z:=(.st 3900143 2 4769022 6953930 6953940 6953881 3900143 617734 25106)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 4377498 4410266 (k:=15) (s:=(.st 3900143 2 4769022 6953930 6953940 6953881 3900143 617734 25106)) (z:=(.st 7006010 7006020 4804752 7006010 7006020 7005966 3928262 622360 25309)) (by decide +kernel) rfl rfl)
    (leaf 4410266 4443034 (k:=15) (s:=(.st 7006010 7006020 4804752 7006010 7006020 7005966 3928262 622360 25309)) (z:=(.st 7058002 7057941 4840524 7057980 7058002 7057941 3957343 627001 25499)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4443034 4475802 (k:=15) (s:=(.st 7058002 7057941 4840524 7057980 7058002 7057941 3957343 627001 25499)) (z:=(.st 7110185 7110187 4876188 7110185 7110187 7110169 3986632 631592 25670)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4475802 4508570 (k:=15) (s:=(.st 7110185 7110187 4876188 7110185 7110187 7110169 3986632 631592 25670)) (z:=(.st 4911999 7162215 4911999 7162215 7162204 7162177 4014179 636248 25865)) (by decide +kernel) rfl rfl)
    (leaf 4508570 4541338 (k:=15) (s:=(.st 4911999 7162215 4911999 7162215 7162204 7162177 4014179 636248 25865)) (z:=(.st 1 2 4947729 7214290 7214298 7214295 4042909 640864 26057)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 4541338 4574106 (k:=15) (s:=(.st 1 2 4947729 7214290 7214298 7214295 4042909 640864 26057)) (z:=(.st 7266399 2 4983294 7266405 7266399 7266391 4072484 645484 26246)) (by decide +kernel) rfl rfl)
    (leaf 4574106 4606874 (k:=15) (s:=(.st 7266399 2 4983294 7266405 7266399 7266391 4072484 645484 26246)) (z:=(.st 5019024 7318486 5019024 7318480 7318486 7318454 4101422 650113 26420)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4606874 4639642 (k:=15) (s:=(.st 5019024 7318486 5019024 7318480 7318486 7318454 4101422 650113 26420)) (z:=(.st 7370352 7370345 5054799 7370345 7370342 7370352 4131517 654754 26617)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4639642 4672410 (k:=15) (s:=(.st 7370352 7370345 5054799 7370345 7370342 7370352 4131517 654754 26617)) (z:=(.st 5090472 7422370 5090472 7422370 7422359 7422327 4160689 659382 26823)) (by decide +kernel) rfl rfl)
    (leaf 4672410 4705178 (k:=15) (s:=(.st 5090472 7422370 5090472 7422370 7422359 7422327 4160689 659382 26823)) (z:=(.st 5126181 2 5126181 7474460 7474453 7474423 4189874 663979 27022)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4705178 4737946 (k:=15) (s:=(.st 5126181 2 5126181 7474460 7474453 7474423 4189874 663979 27022)) (z:=(.st 5161998 7526450 5161998 7526450 7526449 7526398 4219319 668596 27210)) (by decide +kernel) rfl rfl)
    (leaf 4737946 4770714 (k:=15) (s:=(.st 5161998 7526450 5161998 7526450 7526449 7526398 4219319 668596 27210)) (z:=(.st 7578527 7578550 5197782 7578540 7578550 7578527 4248686 673170 27406)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4770714 4803482 (k:=15) (s:=(.st 7578527 7578550 5197782 7578540 7578550 7578527 4248686 673170 27406)) (z:=(.st 5233476 7630546 5233476 7630535 7630546 7630513 4277806 677841 27575)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4803482 4836250 (k:=15) (s:=(.st 5233476 7630546 5233476 7630535 7630546 7630513 4277806 677841 27575)) (z:=(.st 7682598 4306627 5269083 7682580 7682598 7682499 4306627 682499 27765)) (by decide +kernel) rfl rfl)
    (leaf 4836250 4869018 (k:=15) (s:=(.st 7682598 4306627 5269083 7682580 7682598 7682499 4306627 682499 27765)) (z:=(.st 7734660 7734664 5304798 7734660 7734664 7734617 4336124 687101 27952)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 4869018 4901786 (k:=15) (s:=(.st 7734660 7734664 5304798 7734660 7734664 7734617 4336124 687101 27952)) (z:=(.st 5340411 2 5340411 7786675 7786674 7786658 4366843 691708 28139)) (by decide +kernel) rfl rfl)
    (leaf 4901786 4934554 (k:=15) (s:=(.st 5340411 2 5340411 7786675 7786674 7786658 4366843 691708 28139)) (z:=(.st 7838670 7838567 5376198 7838665 7838670 7838567 4395781 696349 28330)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4934554 4967322 (k:=15) (s:=(.st 7838670 7838567 5376198 7838665 7838670 7838567 4395781 696349 28330)) (z:=(.st 7890690 7890687 5411886 7890690 7890687 7890663 4426253 700943 28515)) (by decide +kernel) rfl rfl)
    (leaf 4967322 5000090 (k:=15) (s:=(.st 7890690 7890687 5411886 7890690 7890687 7890663 4426253 700943 28515)) (z:=(.st 2 7942600 5447604 7942600 7942599 7942583 4456036 705580 28721)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 5000090 5032858 (k:=15) (s:=(.st 2 7942600 5447604 7942600 7942599 7942583 4456036 705580 28721)) (z:=(.st 7994497 7994500 5483364 7994500 7994497 7994492 4485793 710236 28906)) (by decide +kernel) rfl rfl)
    (leaf 5032858 5065626 (k:=15) (s:=(.st 7994497 7994500 5483364 7994500 7994497 7994492 4485793 710236 28906)) (z:=(.st 5519067 8046645 5519067 8046645 8046640 8046632 4514536 714843 29089)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5065626 5098394 (k:=15) (s:=(.st 5519067 8046645 5519067 8046645 8046640 8046632 4514536 714843 29089)) (z:=(.st 5554629 2 5554629 8098830 8098846 8098860 4543786 719440 29276)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5098394 5131162 (k:=15) (s:=(.st 5554629 2 5554629 8098830 8098846 8098860 4543786 719440 29276)) (z:=(.st 5590338 8151040 5590338 8151040 8151031 8151011 4572958 724015 29461)) (by decide +kernel) rfl rfl)
    (leaf 5131162 5163930 (k:=15) (s:=(.st 5590338 8151040 5590338 8151040 8151031 8151011 4572958 724015 29461)) (z:=(.st 8203035 2 5626056 8203035 8203027 8203008 4601948 728658 29653)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 5163930 5196698 (k:=15) (s:=(.st 8203035 2 5626056 8203035 8203027 8203008 4601948 728658 29653)) (z:=(.st 5661666 8255149 5661666 8255140 8255149 8255137 4631237 733264 29852)) (by decide +kernel) rfl rfl)
    (leaf 5196698 5229466 (k:=15) (s:=(.st 5661666 8255149 5661666 8255140 8255149 8255137 4631237 733264 29852)) (z:=(.st 2 8307288 5697306 8307275 8307285 8307288 4660682 737866 30032)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5229466 5262234 (k:=15) (s:=(.st 2 8307288 5697306 8307275 8307285 8307288 4660682 737866 30032)) (z:=(.st 5732823 2 5732823 8359355 8359365 8359373 4690426 742494 30228)) (by decide +kernel) rfl rfl)
    (leaf 5262234 5295002 (k:=15) (s:=(.st 5732823 2 5732823 8359355 8359365 8359373 4690426 742494 30228)) (z:=(.st 8411312 5768676 5768676 8411315 8411312 8411304 4720027 747108 30420)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 5295002 5327770 (k:=15) (s:=(.st 8411312 5768676 5768676 8411315 8411312 8411304 4720027 747108 30420)) (z:=(.st 5804439 8463390 5804439 8463390 8463399 8463389 4748783 751718 30613)) (by decide +kernel) rfl rfl)
    (leaf 5327770 5360538 (k:=15) (s:=(.st 5804439 8463390 5804439 8463390 8463399 8463389 4748783 751718 30613)) (z:=(.st 2 5840139 5840139 8515445 8515444 8515419 4778267 756336 30800)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5360538 5393306 (k:=15) (s:=(.st 2 5840139 5840139 8515445 8515444 8515419 4778267 756336 30800)) (z:=(.st 8567538 8567526 5875872 8567535 8567538 8567526 4807322 760940 30989)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5393306 5426074 (k:=15) (s:=(.st 8567538 8567526 5875872 8567535 8567538 8567526 4807322 760940 30989)) (z:=(.st 4836143 2 5911503 8619600 8619597 8619567 4836143 765592 31176)) (by decide +kernel) rfl rfl)
    (leaf 5426074 5458842 (k:=15) (s:=(.st 4836143 2 5911503 8619600 8619597 8619567 4836143 765592 31176)) (z:=(.st 5947092 8671745 5947092 8671745 8671740 8671718 4864613 770226 31364)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 5458842 5491610 (k:=15) (s:=(.st 5947092 8671745 5947092 8671745 8671740 8671718 4864613 770226 31364)) (z:=(.st 8723827 2 5982744 8723825 8723827 8723759 4893811 774851 31552)) (by decide +kernel) rfl rfl)
    (leaf 5491610 5524378 (k:=15) (s:=(.st 8723827 2 5982744 8723825 8723827 8723759 4893811 774851 31552)) (z:=(.st 6018468 8775886 6018468 8775880 8775886 8775866 4922242 779485 31746)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5524378 5557146 (k:=15) (s:=(.st 6018468 8775886 6018468 8775880 8775886 8775866 4922242 779485 31746)) (z:=(.st 8827985 8827987 6054186 8827985 8827987 8827951 4951154 784099 31932)) (by decide +kernel) rfl rfl)
    (leaf 5557146 5589914 (k:=15) (s:=(.st 8827985 8827987 6054186 8827985 8827987 8827951 4951154 784099 31932)) (z:=(.st 8880090 8880102 6089841 8880090 8880102 8880047 4980313 788713 32119)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 5589914 5622682 (k:=15) (s:=(.st 8880090 8880102 6089841 8880090 8880102 8880047 4980313 788713 32119)) (z:=(.st 8932066 8932060 6125604 8932060 8932070 8932066 5009407 793354 32308)) (by decide +kernel) rfl rfl)
    (leaf 5622682 5655450 (k:=15) (s:=(.st 8932066 8932060 6125604 8932060 8932070 8932066 5009407 793354 32308)) (z:=(.st 6161289 8984155 6161289 8984155 8984150 8984096 5038904 797948 32511)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5655450 5688218 (k:=15) (s:=(.st 6161289 8984155 6161289 8984155 8984150 8984096 5038904 797948 32511)) (z:=(.st 9036082 9036135 6197043 9036135 9036132 9036082 5068544 802572 32701)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5688218 5720986 (k:=15) (s:=(.st 9036082 9036135 6197043 9036135 9036132 9036082 5068544 802572 32701)) (z:=(.st 2 6232686 6232686 9088195 9088191 9088189 5097482 807203 32896)) (by decide +kernel) rfl rfl)
    (leaf 5720986 5753754 (k:=15) (s:=(.st 2 6232686 6232686 9088195 9088191 9088189 5097482 807203 32896)) (z:=(.st 9140175 9140187 6268359 9140175 9140187 9140164 5126732 811859 33082)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 5753754 5786522 (k:=15) (s:=(.st 9140175 9140187 6268359 9140175 9140187 9140164 5126732 811859 33082)) (z:=(.st 2 9192194 6304029 9192225 9192218 9192194 5157191 816477 33247)) (by decide +kernel) rfl rfl)
    (leaf 5786522 5819290 (k:=15) (s:=(.st 2 9192194 6304029 9192225 9192218 9192194 5157191 816477 33247)) (z:=(.st 9244305 5186051 6339798 9244290 9244305 9244213 5186051 821108 33420)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5819290 5852058 (k:=15) (s:=(.st 9244305 5186051 6339798 9244290 9244305 9244213 5186051 821108 33420)) (z:=(.st 9296285 9296301 6375624 9296285 9296301 9296276 5215379 825743 33582)) (by decide +kernel) rfl rfl)
    (leaf 5852058 5884826 (k:=15) (s:=(.st 9296285 9296301 6375624 9296285 9296301 9296276 5215379 825743 33582)) (z:=(.st 5243719 2 6411414 9348335 9348360 9348361 5243719 830383 33762)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 5884826 5917594 (k:=15) (s:=(.st 5243719 2 6411414 9348335 9348360 9348361 5243719 830383 33762)) (z:=(.st 9400320 9400321 6447171 9400320 9400321 9400281 5272423 835028 33966)) (by decide +kernel) rfl rfl)
    (leaf 5917594 5950362 (k:=15) (s:=(.st 9400320 9400321 6447171 9400320 9400321 9400281 5272423 835028 33966)) (z:=(.st 5301634 1 6482706 9452515 9452520 9452509 5301634 839640 34143)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5950362 5983130 (k:=15) (s:=(.st 5301634 1 6482706 9452515 9452520 9452509 5301634 839640 34143)) (z:=(.st 9504605 6518454 6518454 9504605 9504600 9504528 5330572 844266 34320)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5983130 6015898 (k:=15) (s:=(.st 9504605 6518454 6518454 9504605 9504600 9504528 5330572 844266 34320)) (z:=(.st 6554166 9556630 6554166 9556630 9556645 9556613 5360368 848890 34490)) (by decide +kernel) rfl rfl)
    (leaf 6015898 6048666 (k:=15) (s:=(.st 6554166 9556630 6554166 9556630 9556645 9556613 5360368 848890 34490)) (z:=(.st 9608704 9608698 6589827 9608685 9608704 9608698 5388799 853529 34692)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 6048666 6081434 (k:=15) (s:=(.st 9608704 9608698 6589827 9608685 9608704 9608698 5388799 853529 34692)) (z:=(.st 9660816 9660810 6625524 9660810 9660819 9660816 5417438 858159 34870)) (by decide +kernel) rfl rfl)
    (leaf 6081434 6114202 (k:=15) (s:=(.st 9660816 9660810 6625524 9660810 9660819 9660816 5417438 858159 34870)) (z:=(.st 6661218 9712830 6661218 9712830 9712829 9712813 5447923 862769 35046)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6114202 6146970 (k:=15) (s:=(.st 6661218 9712830 6661218 9712830 9712829 9712813 5447923 862769 35046)) (z:=(.st 2 9764910 6696909 9764910 9764902 9764821 5476003 867413 35246)) (by decide +kernel) rfl rfl)
    (leaf 6146970 6179738 (k:=15) (s:=(.st 2 9764910 6696909 9764910 9764902 9764821 5476003 867413 35246)) (z:=(.st 9817125 9817143 6732468 9817125 9817143 9817093 5504174 872019 35447)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 6179738 6212506 (k:=15) (s:=(.st 9817125 9817143 6732468 9817125 9817143 9817093 5504174 872019 35447)) (z:=(.st 9869265 9869266 6768141 9869260 9869265 9869266 5534152 876591 35635)) (by decide +kernel) rfl rfl)
    (leaf 6212506 6245274 (k:=15) (s:=(.st 9869265 9869266 6768141 9869260 9869265 9869266 5534152 876591 35635)) (z:=(.st 9921300 9921303 6803694 9921300 9921303 9921263 5562349 881271 35839)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6245274 6278042 (k:=15) (s:=(.st 9921300 9921303 6803694 9921300 9921303 9921263 5562349 881271 35839)) (z:=(.st 6839268 9973474 6839268 9973465 9973474 9973392 5591053 885879 36045)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6278042 6310810 (k:=15) (s:=(.st 6839268 9973474 6839268 9973465 9973474 9973392 5591053 885879 36045)) (z:=(.st 2 6874893 6874893 10025630 10025659 10025587 5619601 890496 36227)) (by decide +kernel) rfl rfl)
    (leaf 6310810 6343578 (k:=15) (s:=(.st 2 6874893 6874893 10025630 10025659 10025587 5619601 890496 36227)) (z:=(.st 10077823 6910593 6910593 10077800 10077823 10077804 5648591 895100 36396)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 6343578 6376346 (k:=15) (s:=(.st 10077823 6910593 6910593 10077800 10077823 10077804 5648591 895100 36396)) (z:=(.st 2 6946248 6946248 10129965 10129966 10129933 5677711 899705 36579)) (by decide +kernel) rfl rfl)
    (leaf 6376346 6409114 (k:=15) (s:=(.st 2 6946248 6946248 10129965 10129966 10129933 5677711 899705 36579)) (z:=(.st 10181965 2 6982071 10181965 10181962 10181908 5706818 904331 36764)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6409114 6441882 (k:=15) (s:=(.st 10181965 2 6982071 10181965 10181962 10181908 5706818 904331 36764)) (z:=(.st 2 7017807 7017807 10233995 10234007 10233982 5735782 908957 36952)) (by decide +kernel) rfl rfl)
    (leaf 6441882 6474650 (k:=15) (s:=(.st 2 7017807 7017807 10233995 10234007 10233982 5735782 908957 36952)) (z:=(.st 10286080 7053366 7053366 10286065 10286080 10286034 5764252 913608 37162)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 6474650 6507418 (k:=15) (s:=(.st 10286080 7053366 7053366 10286065 10286080 10286034 5764252 913608 37162)) (z:=(.st 7089042 10338060 7089042 10338060 10338062 10338042 5793541 918262 37347)) (by decide +kernel) rfl rfl)
    (leaf 6507418 6540186 (k:=15) (s:=(.st 7089042 10338060 7089042 10338060 10338062 10338042 5793541 918262 37347)) (z:=(.st 7124778 10390121 7124778 10390120 10390121 10390094 5822596 922870 37544)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6540186 6572954 (k:=15) (s:=(.st 7124778 10390121 7124778 10390120 10390121 10390094 5822596 922870 37544)) (z:=(.st 10442159 10442157 7160457 10442160 10442159 10442157 5852314 927501 37718)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6572954 6605722 (k:=15) (s:=(.st 10442159 10442157 7160457 10442160 10442159 10442157 5852314 927501 37718)) (z:=(.st 10494230 10494246 7196214 10494230 10494246 10494209 5881798 932106 37896)) (by decide +kernel) rfl rfl)
    (leaf 6605722 6638490 (k:=15) (s:=(.st 10494230 10494246 7196214 10494230 10494246 10494209 5881798 932106 37896)) (z:=(.st 10546186 7231923 7231923 10546180 10546186 10546063 5911321 936751 38096)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 6638490 6671258 (k:=15) (s:=(.st 10546186 7231923 7231923 10546180 10546186 10546063 5911321 936751 38096)) (z:=(.st 7267503 10598295 7267503 10598295 10598301 10598269 5939869 941399 38278)) (by decide +kernel) rfl rfl)
    (leaf 6671258 6704026 (k:=15) (s:=(.st 7267503 10598295 7267503 10598295 10598301 10598269 5939869 941399 38278)) (z:=(.st 10650233 10650260 7303248 10650260 10650276 10650233 5968586 946067 38460)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6704026 6736794 (k:=15) (s:=(.st 10650233 10650260 7303248 10650260 10650276 10650233 5968586 946067 38460)) (z:=(.st 7338957 10702305 7338957 10702305 10702300 10702274 5997199 950704 38658)) (by decide +kernel) rfl rfl)
    (leaf 6736794 6769562 (k:=15) (s:=(.st 7338957 10702305 7338957 10702305 10702300 10702274 5997199 950704 38658)) (z:=(.st 10754156 7374711 7374711 10754150 10754156 10754106 6025643 955414 38850)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 6769562 6802330 (k:=15) (s:=(.st 10754156 7374711 7374711 10754150 10754156 10754106 6025643 955414 38850)) (z:=(.st 10806360 10806369 7410324 10806360 10806369 10806356 6054074 960020 39035)) (by decide +kernel) rfl rfl)
    (leaf 6802330 6835098 (k:=15) (s:=(.st 10806360 10806369 7410324 10806360 10806369 10806356 6054074 960020 39035)) (z:=(.st 10858455 2 7445979 10858455 10858456 10858441 6082544 964679 39206)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6835098 6867866 (k:=15) (s:=(.st 10858455 2 7445979 10858455 10858456 10858441 6082544 964679 39206)) (z:=(.st 10910536 7481541 7481541 10910530 10910536 10910504 6111898 969325 39390)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6867866 6900634 (k:=15) (s:=(.st 10910536 7481541 7481541 10910530 10910536 10910504 6111898 969325 39390)) (z:=(.st 10962560 7517199 7517199 10962550 10962560 10962512 6140719 973975 39583)) (by decide +kernel) rfl rfl)
    (leaf 6900634 6933402 (k:=15) (s:=(.st 10962560 7517199 7517199 10962550 10962560 10962512 6140719 973975 39583)) (z:=(.st 6170333 2 7552863 11014740 11014745 11014707 6170333 978568 39747)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 6933402 6966170 (k:=15) (s:=(.st 6170333 2 7552863 11014740 11014745 11014707 6170333 978568 39747)) (z:=(.st 11066803 7588536 7588536 11066810 11066811 11066803 6199661 983172 39949)) (by decide +kernel) rfl rfl)
    (leaf 6966170 6998938 (k:=15) (s:=(.st 11066803 7588536 7588536 11066810 11066811 11066803 6199661 983172 39949)) (z:=(.st 6228469 11118955 7624209 11118955 11118954 11118866 6228469 987785 40136)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6998938 7031706 (k:=15) (s:=(.st 6228469 11118955 7624209 11118955 11118954 11118866 6228469 987785 40136)) (z:=(.st 11170951 11170965 7659864 11170965 11170992 11170951 6258187 992402 40332)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7031706 7064474 (k:=15) (s:=(.st 11170951 11170965 7659864 11170965 11170992 11170951 6258187 992402 40332)) (z:=(.st 11222946 11222838 7695648 11222940 11222946 11222838 6287021 997057 40521)) (by decide +kernel) rfl rfl)
    (leaf 7064474 7097242 (k:=15) (s:=(.st 11222946 11222838 7695648 11222940 11222946 11222838 6287021 997057 40521)) (z:=(.st 11275022 11275080 7731258 11275080 11275075 11275022 6316661 1001646 40714)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 7097242 7130010 (k:=15) (s:=(.st 11275022 11275080 7731258 11275080 11275075 11275022 6316661 1001646 40714)) (z:=(.st 2 7766964 7766964 11327060 11327071 11327041 6345859 1006286 40908)) (by decide +kernel) rfl rfl)
    (leaf 7130010 7162778 (k:=15) (s:=(.st 2 7766964 7766964 11327060 11327071 11327041 6345859 1006286 40908)) (z:=(.st 7802583 11379190 7802583 11379190 11379193 11379126 6375967 1010883 41084)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7162778 7195546 (k:=15) (s:=(.st 7802583 11379190 7802583 11379190 11379193 11379126 6375967 1010883 41084)) (z:=(.st 11431301 7838256 7838256 11431300 11431301 11431288 6404918 1015490 41280)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7195546 7228314 (k:=15) (s:=(.st 11431301 7838256 7838256 11431300 11431301 11431288 6404918 1015490 41280)) (z:=(.st 11483350 7874049 7874049 11483350 11483346 11483351 6434129 1020101 41463)) (by decide +kernel) rfl rfl)
    (leaf 7228314 7261082 (k:=15) (s:=(.st 11483350 7874049 7874049 11483350 11483346 11483351 6434129 1020101 41463)) (z:=(.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649)) (by decide +kernel) rfl rfl)))))))))
end Replay

open Replay

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a363594_R1.H3 := by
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
