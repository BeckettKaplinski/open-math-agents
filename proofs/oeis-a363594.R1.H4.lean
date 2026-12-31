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
theorem chunk : Span 7261082 11096137 (.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649) (.st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779) := by
  exact (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 7261082 7293850 (k:=15) (s:=(.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649)) (z:=(.st 2 11587555 7945401 11587545 11587555 11587521 6492109 1029345 41833)) (by decide +kernel) rfl rfl)
    (leaf 7293850 7326618 (k:=15) (s:=(.st 2 11587555 7945401 11587545 11587555 11587521 6492109 1029345 41833)) (z:=(.st 7981047 2 7981047 11639515 11639516 11639507 6521567 1034013 42009)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7326618 7359386 (k:=15) (s:=(.st 7981047 2 7981047 11639515 11639516 11639507 6521567 1034013 42009)) (z:=(.st 11691550 11691554 8016801 11691550 11691554 11691537 6550349 1038638 42206)) (by decide +kernel) rfl rfl)
    (leaf 7359386 7392154 (k:=15) (s:=(.st 11691550 11691554 8016801 11691550 11691554 11691537 6550349 1038638 42206)) (z:=(.st 11743615 11743620 8052432 11743615 11743620 11743446 6580444 1043240 42406)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 7392154 7424922 (k:=15) (s:=(.st 11743615 11743620 8052432 11743615 11743620 11743446 6580444 1043240 42406)) (z:=(.st 11795535 2 8088252 11795535 11795532 11795509 6608576 1047908 42600)) (by decide +kernel) rfl rfl)
    (leaf 7424922 7457690 (k:=15) (s:=(.st 11795535 2 8088252 11795535 11795532 11795509 6608576 1047908 42600)) (z:=(.st 11847829 2 8123979 11847825 11847829 11847792 6637046 1052468 42783)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7457690 7490458 (k:=15) (s:=(.st 11847829 2 8123979 11847825 11847829 11847792 6637046 1052468 42783)) (z:=(.st 11899944 6666127 8159604 11899910 11899944 11899899 6666127 1057086 42977)) (by decide +kernel) rfl rfl)
    (leaf 7490458 7523226 (k:=15) (s:=(.st 11899944 6666127 8159604 11899910 11899944 11899899 6666127 1057086 42977)) (z:=(.st 11951984 8195379 8195379 11951985 11951996 11951984 6695923 1061673 43161)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 7523226 7555994 (k:=15) (s:=(.st 11951984 8195379 8195379 11951985 11951996 11951984 6695923 1061673 43161)) (z:=(.st 12004097 2 8231028 12004095 12004097 12004091 6724952 1066289 43355)) (by decide +kernel) rfl rfl)
    (leaf 7555994 7588762 (k:=15) (s:=(.st 12004097 2 8231028 12004095 12004097 12004091 6724952 1066289 43355)) (z:=(.st 8266677 2 8266677 12056050 12056065 12056055 6754618 1070948 43537)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7588762 7621530 (k:=15) (s:=(.st 8266677 2 8266677 12056050 12056065 12056055 6754618 1070948 43537)) (z:=(.st 8302332 12108131 8302332 12108130 12108131 12108118 6783608 1075586 43721)) (by decide +kernel) rfl rfl)
    (leaf 7621530 7654298 (k:=15) (s:=(.st 8302332 12108131 8302332 12108130 12108131 12108118 6783608 1075586 43721)) (z:=(.st 8338023 12160057 8338023 12160060 12160057 12160038 6813586 1080239 43905)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 7654298 7687066 (k:=15) (s:=(.st 8338023 12160057 8338023 12160060 12160057 12160038 6813586 1080239 43905)) (z:=(.st 2 8373681 8373681 12212005 12212011 12211958 6842771 1084910 44094)) (by decide +kernel) rfl rfl)
    (leaf 7687066 7719834 (k:=15) (s:=(.st 2 8373681 8373681 12212005 12212011 12211958 6842771 1084910 44094)) (z:=(.st 8409444 12264075 8409444 12264075 12264077 12264065 6872372 1089512 44271)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7719834 7752602 (k:=15) (s:=(.st 8409444 12264075 8409444 12264075 12264077 12264065 6872372 1089512 44271)) (z:=(.st 12316018 8445267 8445267 12316050 12316052 12316018 6901271 1094154 44455)) (by decide +kernel) rfl rfl)
    (leaf 7752602 7785370 (k:=15) (s:=(.st 12316018 8445267 8445267 12316050 12316052 12316018 6901271 1094154 44455)) (z:=(.st 12368062 8480889 8480889 12368060 12368062 12368059 6931132 1098800 44631)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (glue
    (leaf 7785370 7818138 (k:=15) (s:=(.st 12368062 8480889 8480889 12368060 12368062 12368059 6931132 1098800 44631)) (z:=(.st 12420090 12420107 8516553 12420090 12420107 12420034 6960343 1103455 44805)) (by decide +kernel) rfl rfl)
    (leaf 7818138 7850906 (k:=15) (s:=(.st 12420090 12420107 8516553 12420090 12420107 12420034 6960343 1103455 44805)) (z:=(.st 12471976 1 8552316 12471990 12472005 12471976 6989333 1108118 45003)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7850906 7883674 (k:=15) (s:=(.st 12471976 1 8552316 12471990 12472005 12471976 6989333 1108118 45003)) (z:=(.st 12524145 12524155 8587893 12524145 12524155 12524138 7018453 1112726 45197)) (by decide +kernel) rfl rfl)
    (leaf 7883674 7916442 (k:=15) (s:=(.st 12524145 12524155 8587893 12524145 12524155 12524138 7018453 1112726 45197)) (z:=(.st 8623611 12576175 8623611 12576175 12576172 12576146 7048249 1117342 45384)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 7916442 7949210 (k:=15) (s:=(.st 8623611 12576175 8623611 12576175 12576172 12576146 7048249 1117342 45384)) (z:=(.st 12628175 8659362 8659362 12628160 12628175 12628044 7077746 1121970 45573)) (by decide +kernel) rfl rfl)
    (leaf 7949210 7981978 (k:=15) (s:=(.st 12628175 8659362 8659362 12628160 12628175 12628044 7077746 1121970 45573)) (z:=(.st 8694999 12680330 8694999 12680330 12680325 12680327 7106788 1126551 45776)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7981978 8014746 (k:=15) (s:=(.st 8694999 12680330 8694999 12680330 12680325 12680327 7106788 1126551 45776)) (z:=(.st 12732321 2 8730894 12732315 12732321 12732302 7135258 1131179 45966)) (by decide +kernel) rfl rfl)
    (leaf 8014746 8047514 (k:=15) (s:=(.st 12732321 2 8730894 12732315 12732321 12732302 7135258 1131179 45966)) (z:=(.st 12784422 12784425 8766531 12784425 12784422 12784376 7163897 1135812 46159)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 8047514 8080282 (k:=15) (s:=(.st 12784422 12784425 8766531 12784425 12784422 12784376 7163897 1135812 46159)) (z:=(.st 12836348 8802324 8802324 12836340 12836348 12836274 7193147 1140472 46341)) (by decide +kernel) rfl rfl)
    (leaf 8080282 8113050 (k:=15) (s:=(.st 12836348 8802324 8802324 12836340 12836348 12836274 7193147 1140472 46341)) (z:=(.st 8838054 12888400 8838054 12888385 12888400 12888381 7221448 1145108 46537)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8113050 8145818 (k:=15) (s:=(.st 8838054 12888400 8838054 12888385 12888400 12888381 7221448 1145108 46537)) (z:=(.st 2 12940495 8873751 12940495 12940501 12940488 7250542 1149721 46721)) (by decide +kernel) rfl rfl)
    (leaf 8145818 8178586 (k:=15) (s:=(.st 2 12940495 8873751 12940495 12940501 12940488 7250542 1149721 46721)) (z:=(.st 7279168 1 8909382 12992595 12992588 12992551 7279168 1154359 46914)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 8178586 8211354 (k:=15) (s:=(.st 7279168 1 8909382 12992595 12992588 12992551 7279168 1154359 46914)) (z:=(.st 13044591 13044590 8945151 13044590 13044591 13044559 7307768 1158994 47116)) (by decide +kernel) rfl rfl)
    (leaf 8211354 8244122 (k:=15) (s:=(.st 13044591 13044590 8945151 13044590 13044591 13044559 7307768 1158994 47116)) (z:=(.st 2 13096732 8980767 13096755 13096748 13096732 7336277 1163617 47303)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8244122 8276890 (k:=15) (s:=(.st 2 13096732 8980767 13096755 13096748 13096732 7336277 1163617 47303)) (z:=(.st 13148755 2 9016533 13148755 13148751 13148729 7364474 1168265 47505)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8276890 8309658 (k:=15) (s:=(.st 13148755 2 9016533 13148755 13148751 13148729 7364474 1168265 47505)) (z:=(.st 13200750 13200754 9052368 13200750 13200754 13200682 7393412 1172891 47695)) (by decide +kernel) rfl rfl)
    (leaf 8309658 8342426 (k:=15) (s:=(.st 13200750 13200754 9052368 13200750 13200754 13200682 7393412 1172891 47695)) (z:=(.st 13252869 13252865 9088038 13252865 13252869 13252844 7422818 1177496 47875)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 8342426 8375194 (k:=15) (s:=(.st 13252869 13252865 9088038 13252865 13252869 13252844 7422818 1177496 47875)) (z:=(.st 9123921 2 9123921 13304525 13304529 13304522 7453043 1182173 48087)) (by decide +kernel) rfl rfl)
    (leaf 8375194 8407962 (k:=15) (s:=(.st 9123921 2 9123921 13304525 13304529 13304522 7453043 1182173 48087)) (z:=(.st 13356609 2 9159663 13356610 13356609 13356607 7482163 1186774 48279)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8407962 8440730 (k:=15) (s:=(.st 13356609 2 9159663 13356610 13356609 13356607 7482163 1186774 48279)) (z:=(.st 13408635 13408654 9195504 13408635 13408654 13408604 7511309 1191382 48463)) (by decide +kernel) rfl rfl)
    (leaf 8440730 8473498 (k:=15) (s:=(.st 13408635 13408654 9195504 13408635 13408654 13408604 7511309 1191382 48463)) (z:=(.st 9231192 13460845 9231192 13460845 13460846 13460799 7540832 1195959 48636)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 8473498 8481690 (k:=13) (s:=(.st 9231192 13460845 9231192 13460845 13460846 13460799 7540832 1195959 48636)) (z:=(.st 13473895 9240159 9240159 13473895 13473908 13473823 7547839 1197106 48681)) (by decide +kernel) rfl rfl)
    (leaf 8481690 8485786 (k:=12) (s:=(.st 13473895 9240159 9240159 13473895 13473908 13473823 7547839 1197106 48681)) (z:=(.st 2 13480474 9244602 13480455 13480474 13480456 7551154 1197672 48705)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8485786 8487834 (k:=11) (s:=(.st 2 13480474 9244602 13480455 13480474 13480456 7551154 1197672 48705)) (z:=(.st 13483712 13483735 9246813 13483735 13483743 13483712 7552922 1197961 48717)) (by decide +kernel) rfl rfl)
    (leaf 8487834 8488858 (k:=10) (s:=(.st 13483712 13483735 9246813 13483735 13483743 13483712 7552922 1197961 48717)) (z:=(.st 9247944 13485367 9247944 13485350 13485367 13485351 7553858 1198104 48720)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 8488858 8489114 (k:=8) (s:=(.st 9247944 13485367 9247944 13485350 13485367 13485351 7553858 1198104 48720)) (z:=(.st 13485773 9248229 9248229 13485770 13485773 13485769 7553936 1198139 48722)) (by decide +kernel) rfl rfl)
    (leaf 8489114 8489116 (k:=1) (s:=(.st 13485773 9248229 9248229 13485770 13485773 13485769 7553936 1198139 48722)) (z:=(.st 2 13485775 9248229 13485775 13485773 13485769 7553936 1198140 48722)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8489116 8489117 (k:=0) (s:=(.st 2 13485775 9248229 13485775 13485773 13485769 7553936 1198140 48722)) (z:=(.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722)) (by decide +kernel) rfl rfl)
    (leaf 8489117 8489118 (k:=0) (s:=(.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722)) (z:=(.st 9248238 13485780 9248238 13485775 13485780 13485769 7553936 1198140 48722)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 8489118 8489119 (k:=0) (s:=(.st 9248238 13485780 9248238 13485775 13485780 13485769 7553936 1198140 48722)) (z:=(.st 13485780 7553962 9248238 13485775 13485780 13485769 7553962 1198140 48722)) (by decide +kernel) rfl rfl)
    (leaf 8489119 8489120 (k:=0) (s:=(.st 13485780 7553962 9248238 13485775 13485780 13485769 7553962 1198140 48722)) (z:=(.st 7553962 1 9248238 13485775 13485780 13485769 7553962 1198140 48723)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8489120 8521888 (k:=15) (s:=(.st 7553962 1 9248238 13485775 13485780 13485769 7553962 1198140 48723)) (z:=(.st 9283818 13537804 9283818 13537805 13537804 13537766 7583173 1202801 48911)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8521888 8554656 (k:=15) (s:=(.st 9283818 13537804 9283818 13537805 13537804 13537766 7583173 1202801 48911)) (z:=(.st 13589829 2 9319554 13589850 13589863 13589829 7612189 1207414 49106)) (by decide +kernel) rfl rfl)
    (leaf 8554656 8587424 (k:=15) (s:=(.st 13589829 2 9319554 13589850 13589863 13589829 7612189 1207414 49106)) (z:=(.st 9355173 13641935 9355173 13641935 13641943 13641892 7641283 1212042 49303)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 8587424 8620192 (k:=15) (s:=(.st 9355173 13641935 9355173 13641935 13641943 13641892 7641283 1212042 49303)) (z:=(.st 13693999 9390879 9390879 13694000 13694016 13693999 7670819 1216630 49507)) (by decide +kernel) rfl rfl)
    (leaf 8620192 8652960 (k:=15) (s:=(.st 13693999 9390879 9390879 13694000 13694016 13693999 7670819 1216630 49507)) (z:=(.st 9426702 13746100 9426702 13746100 13746089 13746073 7700134 1221216 49689)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8652960 8685728 (k:=15) (s:=(.st 9426702 13746100 9426702 13746100 13746089 13746073 7700134 1221216 49689)) (z:=(.st 9462336 13798180 9462336 13798180 13798183 13798158 7729787 1225819 49885)) (by decide +kernel) rfl rfl)
    (leaf 8685728 8718496 (k:=15) (s:=(.st 9462336 13798180 9462336 13798180 13798183 13798158 7729787 1225819 49885)) (z:=(.st 9498033 13850270 9498033 13850260 13850270 13850188 7759193 1230424 50080)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 8718496 8751264 (k:=15) (s:=(.st 9498033 13850270 9498033 13850260 13850270 13850188 7759193 1230424 50080)) (z:=(.st 13902405 7788092 9533679 13902405 13902406 13902372 7788092 1235016 50285)) (by decide +kernel) rfl rfl)
    (leaf 8751264 8784032 (k:=15) (s:=(.st 13902405 7788092 9533679 13902405 13902406 13902372 7788092 1235016 50285)) (z:=(.st 9569517 13954385 9569517 13954385 13954381 13954347 7817056 1239657 50462)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8784032 8816800 (k:=15) (s:=(.st 9569517 13954385 9569517 13954385 13954381 13954347 7817056 1239657 50462)) (z:=(.st 9605307 14006370 9605307 14006370 14006363 14006344 7845461 1244304 50658)) (by decide +kernel) rfl rfl)
    (leaf 8816800 8849568 (k:=15) (s:=(.st 9605307 14006370 9605307 14006370 14006363 14006344 7845461 1244304 50658)) (z:=(.st 14058297 14058360 9641106 14058360 14058366 14058297 7874698 1248936 50843)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 8849568 8882336 (k:=15) (s:=(.st 14058297 14058360 9641106 14058360 14058366 14058297 7874698 1248936 50843)) (z:=(.st 9676797 2 9676797 14110340 14110355 14110338 7903909 1253594 51020)) (by decide +kernel) rfl rfl)
    (leaf 8882336 8915104 (k:=15) (s:=(.st 9676797 2 9676797 14110340 14110355 14110338 7903909 1253594 51020)) (z:=(.st 9712491 14162450 9712491 14162450 14162456 14162434 7933237 1258198 51205)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8915104 8947872 (k:=15) (s:=(.st 9712491 14162450 9712491 14162450 14162456 14162434 7933237 1258198 51205)) (z:=(.st 7962877 14214424 9748086 14214420 14214424 14214376 7962877 1262860 51397)) (by decide +kernel) rfl rfl)
    (leaf 8947872 8980640 (k:=15) (s:=(.st 7962877 14214424 9748086 14214420 14214424 14214376 7962877 1262860 51397)) (z:=(.st 14266540 14266539 9783684 14266540 14266539 14266538 7992088 1267471 51590)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 8980640 9013408 (k:=15) (s:=(.st 14266540 14266539 9783684 14266540 14266539 14266538 7992088 1267471 51590)) (z:=(.st 14318633 14318635 9819342 14318635 14318633 14318623 8021312 1272082 51784)) (by decide +kernel) rfl rfl)
    (leaf 9013408 9046176 (k:=15) (s:=(.st 14318633 14318635 9819342 14318635 14318633 14318623 8021312 1272082 51784)) (z:=(.st 9854991 14370820 9854991 14370820 14370825 14370796 8051602 1276629 51975)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9046176 9078944 (k:=15) (s:=(.st 9854991 14370820 9854991 14370820 14370825 14370796 8051602 1276629 51975)) (z:=(.st 14422926 14422892 9890631 14422910 14422926 14422892 8080748 1281263 52153)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9078944 9111712 (k:=15) (s:=(.st 14422926 14422892 9890631 14422910 14422926 14422892 8080748 1281263 52153)) (z:=(.st 9926403 14474890 9926403 14474890 14474887 14474823 8109257 1285927 52340)) (by decide +kernel) rfl rfl)
    (leaf 9111712 9144480 (k:=15) (s:=(.st 9926403 14474890 9926403 14474890 14474887 14474823 8109257 1285927 52340)) (z:=(.st 14527055 14527065 9962103 14527055 14527065 14527062 8137207 1290548 52523)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 9144480 9177248 (k:=15) (s:=(.st 14527055 14527065 9962103 14527055 14527065 14527062 8137207 1290548 52523)) (z:=(.st 2 9997761 9997761 14579045 14579047 14578993 8165807 1295198 52743)) (by decide +kernel) rfl rfl)
    (leaf 9177248 9210016 (k:=15) (s:=(.st 2 9997761 9997761 14579045 14579047 14578993 8165807 1295198 52743)) (z:=(.st 2 10033446 10033446 14631125 14631120 14631034 8194784 1299833 52922)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9210016 9242784 (k:=15) (s:=(.st 2 10033446 10033446 14631125 14631120 14631034 8194784 1299833 52922)) (z:=(.st 10069137 2 10069137 14683190 14683193 14683174 8224333 1304436 53110)) (by decide +kernel) rfl rfl)
    (leaf 9242784 9275552 (k:=15) (s:=(.st 10069137 2 10069137 14683190 14683193 14683174 8224333 1304436 53110)) (z:=(.st 14735100 14735119 10104921 14735100 14735119 14735083 8253778 1309097 53287)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 9275552 9308320 (k:=15) (s:=(.st 14735100 14735119 10104921 14735100 14735119 14735083 8253778 1309097 53287)) (z:=(.st 14787165 14787146 10140657 14787165 14787164 14787146 8283613 1313689 53479)) (by decide +kernel) rfl rfl)
    (leaf 9308320 9341088 (k:=15) (s:=(.st 14787165 14787146 10140657 14787165 14787164 14787146 8283613 1313689 53479)) (z:=(.st 14839235 10176354 10176354 14839235 14839230 14839231 8312408 1318321 53667)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9341088 9373856 (k:=15) (s:=(.st 14839235 10176354 10176354 14839235 14839230 14839231 8312408 1318321 53667)) (z:=(.st 14891316 14891355 10212018 14891355 14891352 14891316 8340527 1322964 53855)) (by decide +kernel) rfl rfl)
    (leaf 9373856 9406624 (k:=15) (s:=(.st 14891316 14891355 10212018 14891355 14891352 14891316 8340527 1322964 53855)) (z:=(.st 14943502 14943478 10247679 14943435 14943502 14943478 8369608 1327571 54044)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 9406624 9439392 (k:=15) (s:=(.st 14943502 14943478 10247679 14943435 14943502 14943478 8369608 1327571 54044)) (z:=(.st 10283403 14995500 10283403 14995500 14995491 14995486 8398364 1332206 54241)) (by decide +kernel) rfl rfl)
    (leaf 9439392 9472160 (k:=15) (s:=(.st 10283403 14995500 10283403 14995500 14995491 14995486 8398364 1332206 54241)) (z:=(.st 10319139 2 10319139 15047555 15047550 15047538 8427016 1336833 54435)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9472160 9504928 (k:=15) (s:=(.st 10319139 2 10319139 15047555 15047550 15047538 8427016 1336833 54435)) (z:=(.st 10354836 15099670 10354836 15099670 15099665 15099667 8456669 1341419 54623)) (by decide +kernel) rfl rfl)
    (leaf 9504928 9537696 (k:=15) (s:=(.st 10354836 15099670 10354836 15099670 15099665 15099667 8456669 1341419 54623)) (z:=(.st 15151584 15151587 10390689 15151580 15151584 15151587 8484827 1346083 54825)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 9537696 9570464 (k:=15) (s:=(.st 15151584 15151587 10390689 15151580 15151584 15151587 8484827 1346083 54825)) (z:=(.st 15203625 2 10426512 15203625 15203622 15203617 8513492 1350700 55016)) (by decide +kernel) rfl rfl)
    (leaf 9570464 9603232 (k:=15) (s:=(.st 15203625 2 10426512 15203625 15203622 15203617 8513492 1350700 55016)) (z:=(.st 15255595 15255597 10462308 15255595 15255597 15255559 8542274 1355338 55217)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9603232 9636000 (k:=15) (s:=(.st 15255595 15255597 10462308 15255595 15255597 15255559 8542274 1355338 55217)) (z:=(.st 15307712 10497846 10497846 15307690 15307712 15307688 8571394 1359981 55401)) (by decide +kernel) rfl rfl)
    (leaf 9636000 9668768 (k:=15) (s:=(.st 15307712 10497846 10497846 15307690 15307712 15307688 8571394 1359981 55401)) (z:=(.st 10533507 15359751 10533507 15359740 15359750 15359751 8600527 1364614 55591)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (glue
    (leaf 9668768 9701536 (k:=15) (s:=(.st 10533507 15359751 10533507 15359740 15359750 15359751 8600527 1364614 55591)) (z:=(.st 10569231 15411745 10569231 15411745 15411746 15411693 8630362 1369228 55786)) (by decide +kernel) rfl rfl)
    (leaf 9701536 9734304 (k:=15) (s:=(.st 10569231 15411745 10569231 15411745 15411746 15411693 8630362 1369228 55786)) (z:=(.st 15463775 2 10604808 15463775 15463770 15463734 8659729 1373881 55975)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9734304 9767072 (k:=15) (s:=(.st 15463775 2 10604808 15463775 15463770 15463734 8659729 1373881 55975)) (z:=(.st 10640472 15515930 10640472 15515930 15515927 15515874 8689369 1378471 56154)) (by decide +kernel) rfl rfl)
    (leaf 9767072 9799840 (k:=15) (s:=(.st 10640472 15515930 10640472 15515930 15515927 15515874 8689369 1378471 56154)) (z:=(.st 15568080 15568084 10676163 15568080 15568084 15568058 8718112 1383068 56344)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 9799840 9832608 (k:=15) (s:=(.st 15568080 15568084 10676163 15568080 15568084 15568058 8718112 1383068 56344)) (z:=(.st 10711893 15620140 10711893 15620140 15620129 15620099 8747128 1387705 56520)) (by decide +kernel) rfl rfl)
    (leaf 9832608 9865376 (k:=15) (s:=(.st 10711893 15620140 10711893 15620140 15620129 15620099 8747128 1387705 56520)) (z:=(.st 2 10747596 10747596 15672235 15672230 15672217 8776079 1392301 56725)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9865376 9898144 (k:=15) (s:=(.st 2 10747596 10747596 15672235 15672230 15672217 8776079 1392301 56725)) (z:=(.st 15724215 15724203 10783392 15724215 15724212 15724203 8804744 1396940 56922)) (by decide +kernel) rfl rfl)
    (leaf 9898144 9930912 (k:=15) (s:=(.st 15724215 15724203 10783392 15724215 15724212 15724203 8804744 1396940 56922)) (z:=(.st 15776390 15776387 10819056 15776385 15776390 15776387 8833357 1401542 57113)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 9930912 9963680 (k:=15) (s:=(.st 15776390 15776387 10819056 15776385 15776390 15776387 8833357 1401542 57113)) (z:=(.st 2 10854777 10854777 15828445 15828442 15828439 8862958 1406142 57306)) (by decide +kernel) rfl rfl)
    (leaf 9963680 9996448 (k:=15) (s:=(.st 2 10854777 10854777 15828445 15828442 15828439 8862958 1406142 57306)) (z:=(.st 10890381 15880485 10890381 15880485 15880487 15880381 8892572 1410789 57487)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9996448 10029216 (k:=15) (s:=(.st 10890381 15880485 10890381 15880485 15880487 15880381 8892572 1410789 57487)) (z:=(.st 10926072 15932550 10926072 15932550 15932574 15932521 8922563 1415386 57666)) (by decide +kernel) rfl rfl)
    (leaf 10029216 10061984 (k:=15) (s:=(.st 10926072 15932550 10926072 15932550 15932574 15932521 8922563 1415386 57666)) (z:=(.st 2 10961703 10961703 15984690 15984689 15984683 8951839 1419994 57852)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 10061984 10094752 (k:=15) (s:=(.st 2 10961703 10961703 15984690 15984689 15984683 8951839 1419994 57852)) (z:=(.st 10997484 16036785 10997484 16036785 16036783 16036691 8981323 1424585 58036)) (by decide +kernel) rfl rfl)
    (leaf 10094752 10127520 (k:=15) (s:=(.st 10997484 16036785 10997484 16036785 16036783 16036691 8981323 1424585 58036)) (z:=(.st 16088905 16088886 11033166 16088905 16088898 16088886 9010066 1429203 58220)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10127520 10160288 (k:=15) (s:=(.st 16088905 16088886 11033166 16088905 16088898 16088886 9010066 1429203 58220)) (z:=(.st 16141034 16141026 11068698 16141035 16141034 16141026 9039719 1433815 58411)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10160288 10193056 (k:=15) (s:=(.st 16141034 16141026 11068698 16141035 16141034 16141026 9039719 1433815 58411)) (z:=(.st 16192975 11104497 11104497 16192975 16192988 16192957 9068137 1438481 58602)) (by decide +kernel) rfl rfl)
    (leaf 10193056 10225824 (k:=15) (s:=(.st 16192975 11104497 11104497 16192975 16192988 16192957 9068137 1438481 58602)) (z:=(.st 16245250 11140197 11140197 16245235 16245250 16245174 9097166 1443023 58801)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 10225824 10258592 (k:=15) (s:=(.st 16245250 11140197 11140197 16245235 16245250 16245174 9097166 1443023 58801)) (z:=(.st 11175891 16297440 11175891 16297440 16297421 16297369 9125441 1447638 58979)) (by decide +kernel) rfl rfl)
    (leaf 10258592 10291360 (k:=15) (s:=(.st 11175891 16297440 11175891 16297440 16297421 16297369 9125441 1447638 58979)) (z:=(.st 2 16349335 11211699 16349335 16349333 16349322 9154886 1452282 59169)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10291360 10324128 (k:=15) (s:=(.st 2 16349335 11211699 16349335 16349333 16349322 9154886 1452282 59169)) (z:=(.st 16401400 16401399 11247426 16401400 16401399 16401374 9183733 1456898 59366)) (by decide +kernel) rfl rfl)
    (leaf 10324128 10356896 (k:=15) (s:=(.st 16401400 16401399 11247426 16401400 16401399 16401374 9183733 1456898 59366)) (z:=(.st 16453563 16453503 11283108 16453550 16453563 16453503 9211891 1461510 59566)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 10356896 10389664 (k:=15) (s:=(.st 16453563 16453503 11283108 16453550 16453563 16453503 9211891 1461510 59566)) (z:=(.st 11318688 16505622 11318688 16505620 16505622 16505599 9241219 1466153 59751)) (by decide +kernel) rfl rfl)
    (leaf 10389664 10422432 (k:=15) (s:=(.st 11318688 16505622 11318688 16505620 16505622 16505599 9241219 1466153 59751)) (z:=(.st 11354271 16557675 11354271 16557675 16557674 16557662 9269923 1470802 59954)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10422432 10455200 (k:=15) (s:=(.st 11354271 16557675 11354271 16557675 16557674 16557662 9269923 1470802 59954)) (z:=(.st 2 11389929 11389929 16609665 16609663 16609626 9299173 1475453 60147)) (by decide +kernel) rfl rfl)
    (leaf 10455200 10487968 (k:=15) (s:=(.st 2 11389929 11389929 16609665 16609663 16609626 9299173 1475453 60147)) (z:=(.st 16661701 9328514 11425737 16661700 16661701 16661623 9328514 1480058 60334)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 10487968 10520736 (k:=15) (s:=(.st 16661701 9328514 11425737 16661700 16661701 16661623 9328514 1480058 60334)) (z:=(.st 16713564 16713554 11461518 16713560 16713564 16713554 9358154 1484723 60519)) (by decide +kernel) rfl rfl)
    (leaf 10520736 10553504 (k:=15) (s:=(.st 16713564 16713554 11461518 16713560 16713564 16713554 9358154 1484723 60519)) (z:=(.st 16765639 2 11497272 16765675 16765686 16765639 9387313 1489311 60711)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10553504 10586272 (k:=15) (s:=(.st 16765639 2 11497272 16765675 16765686 16765639 9387313 1489311 60711)) (z:=(.st 11532846 16817765 11532846 16817765 16817780 16817669 9415757 1493971 60902)) (by decide +kernel) rfl rfl)
    (leaf 10586272 10619040 (k:=15) (s:=(.st 11532846 16817765 11532846 16817765 16817780 16817669 9415757 1493971 60902)) (z:=(.st 16869874 16869864 11568432 16869870 16869874 16869864 9444773 1498596 61096)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 10619040 10651808 (k:=15) (s:=(.st 16869874 16869864 11568432 16869870 16869874 16869864 9444773 1498596 61096)) (z:=(.st 16921955 11604192 11604192 16921955 16921947 16921916 9474166 1503196 61278)) (by decide +kernel) rfl rfl)
    (leaf 10651808 10684576 (k:=15) (s:=(.st 16921955 11604192 11604192 16921955 16921947 16921916 9474166 1503196 61278)) (z:=(.st 16974095 2 11639856 16974095 16974090 16974078 9502337 1507821 61473)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10684576 10717344 (k:=15) (s:=(.st 16974095 2 11639856 16974095 16974090 16974078 9502337 1507821 61473)) (z:=(.st 17026175 2 11675487 17026175 17026184 17026174 9532016 1512440 61651)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10717344 10750112 (k:=15) (s:=(.st 17026175 2 11675487 17026175 17026184 17026174 9532016 1512440 61651)) (z:=(.st 2 17078194 11711226 17078175 17078194 17078171 9561344 1517088 61822)) (by decide +kernel) rfl rfl)
    (leaf 10750112 10782880 (k:=15) (s:=(.st 2 17078194 11711226 17078175 17078194 17078171 9561344 1517088 61822)) (z:=(.st 11746899 17130250 11746899 17130250 17130239 17130124 9590321 1521742 61996)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 10782880 10815648 (k:=15) (s:=(.st 11746899 17130250 11746899 17130250 17130239 17130124 9590321 1521742 61996)) (z:=(.st 17182207 17182210 11782572 17182210 17182207 17182176 9619844 1526404 62170)) (by decide +kernel) rfl rfl)
    (leaf 10815648 10848416 (k:=15) (s:=(.st 17182207 17182210 11782572 17182210 17182207 17182176 9619844 1526404 62170)) (z:=(.st 11818263 17234285 11818263 17234285 17234273 17234162 9648314 1531040 62369)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10848416 10881184 (k:=15) (s:=(.st 11818263 17234285 11818263 17234285 17234273 17234162 9648314 1531040 62369)) (z:=(.st 2 11853939 11853939 17286355 17286360 17286357 9677317 1535659 62558)) (by decide +kernel) rfl rfl)
    (leaf 10881184 10913952 (k:=15) (s:=(.st 2 11853939 11853939 17286355 17286360 17286357 9677317 1535659 62558)) (z:=(.st 2 17338360 11889609 17338360 17338349 17338299 9707113 1540298 62739)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 10913952 10946720 (k:=15) (s:=(.st 2 17338360 11889609 17338360 17338349 17338299 9707113 1540298 62739)) (z:=(.st 17390445 17390464 11925192 17390445 17390464 17390417 9736337 1544937 62919)) (by decide +kernel) rfl rfl)
    (leaf 10946720 10979488 (k:=15) (s:=(.st 17390445 17390464 11925192 17390445 17390464 17390417 9736337 1544937 62919)) (z:=(.st 17442537 17442546 11960904 17442520 17442537 17442546 9765418 1549554 63103)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10979488 11012256 (k:=15) (s:=(.st 17442537 17442546 11960904 17442520 17442537 17442546 9765418 1549554 63103)) (z:=(.st 2 17494740 11996409 17494740 17494736 17494664 9794837 1554157 63292)) (by decide +kernel) rfl rfl)
    (leaf 11012256 11045024 (k:=15) (s:=(.st 2 17494740 11996409 17494740 17494736 17494664 9794837 1554157 63292)) (z:=(.st 17546793 9824516 12031962 17546820 17546830 17546793 9824516 1558769 63491)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (glue
    (leaf 11045024 11077792 (k:=15) (s:=(.st 17546793 9824516 12031962 17546820 17546830 17546793 9824516 1558769 63491)) (z:=(.st 17598867 2 12067644 17598860 17598861 17598867 9853909 1563395 63681)) (by decide +kernel) rfl rfl)
    (leaf 11077792 11094176 (k:=14) (s:=(.st 17598867 2 12067644 17598860 17598861 17598867 9853909 1563395 63681)) (z:=(.st 17624816 17624855 12085587 17624855 17624859 17624816 9868274 1565717 63768)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 11094176 11095200 (k:=10) (s:=(.st 17624816 17624855 12085587 17624855 17624859 17624816 9868274 1565717 63768)) (z:=(.st 17626480 12086703 12086703 17626480 17626497 17626444 9869119 1565860 63775)) (by decide +kernel) rfl rfl)
    (leaf 11095200 11095712 (k:=9) (s:=(.st 17626480 12086703 12086703 17626480 17626497 17626444 9869119 1565860 63775)) (z:=(.st 17627302 9869743 12087261 17627280 17627302 17627258 9869743 1565932 63777)) (by decide +kernel) rfl rfl)))
    (glue
    (glue
    (leaf 11095712 11095968 (k:=8) (s:=(.st 17627302 9869743 12087261 17627280 17627302 17627258 9869743 1565932 63777)) (z:=(.st 2 12087543 12087543 17627695 17627701 17627698 9869821 1565970 63779)) (by decide +kernel) rfl rfl)
    (leaf 11095968 11096096 (k:=7) (s:=(.st 2 12087543 12087543 17627695 17627701 17627698 9869821 1565970 63779)) (z:=(.st 2 12087678 12087678 17627905 17627904 17627907 9869938 1565987 63779)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 11096096 11096128 (k:=5) (s:=(.st 2 12087678 12087678 17627905 17627904 17627907 9869938 1565987 63779)) (z:=(.st 17627960 17627951 12087711 17627955 17627960 17627951 9869977 1565992 63779)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11096128 11096136 (k:=3) (s:=(.st 17627960 17627951 12087711 17627955 17627960 17627951 9869977 1565992 63779)) (z:=(.st 17627962 12087717 12087717 17627970 17627974 17627962 9869977 1565993 63779)) (by decide +kernel) rfl rfl)
    (leaf 11096136 11096137 (k:=0) (s:=(.st 17627962 12087717 12087717 17627970 17627974 17627962 9869977 1565993 63779)) (z:=(.st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779)) (by decide +kernel) rfl rfl)))))))))
end Replay

open Replay

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a363594_R1.H4 := by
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
