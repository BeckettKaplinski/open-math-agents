import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R1

-- Reduction truncated-octahedron-clusters-most-contacts.R1.H1.R1 of step truncated-octahedron-clusters-most-contacts.R1.H1
-- Credit: @0thomas
-- Source: https://arxiv.org/abs/2609.31331 (Strachan, Conjecture 2)
-- Source: https://github.com/DelicateNorman/pc-90112/blob/main/proof.md
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b864db58482b3641862b6481b14fd8a5d34c57ec/reductions/truncated-octahedron-clusters-most-contacts.R2.lean (via LTS Wiki)

/-!
Write r = k - 1. Minimize r times the contact deficit minus three times
the population over all packings up to the target size. Break ties in
favour of fewer sites. A violation forces a large minimizer. Deleting
any nonempty part is strictly worse, which gives quantitative expansion
of all cuts and a density condition on every departure from FCC.

The remaining comparison in H4 asks for a numerical profile of this
minimizer. It need not describe the actual packing. Even the orientations
of successive layers of a close-packed stack need not agree. The profile
functional is from the layer argument of Zhang and Cui, also used by
@drdedge in the second reduction of the original problem. Here we permit
13/80 extra loss and charge all the missing sites at rate 3/r.
-/

open Finset OMA.S_truncated_octahedron_clusters_most_contacts
namespace OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1

/-- The scalar mass partition. This assertion involves only real numbers
and a composition of an integer. It is independent of all packings. -/
def H1 : Prop :=
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  ∀ n : ℕ, 38 ≤ n → ∀ (h : ℕ) (m : ℕ → ℕ),
    (∀ i < h, 0 < m i) → (∑ i ∈ range h, m i) = n →
    ∃ s : ℕ → ℝ, s 0 = -3/2 ∧ s h = 3/2 ∧ (∀ i ≤ h, |s i| ≤ 3/2) ∧
    432 * (n : ℝ)^2 ≤ ((∑ i ∈ range h, ((s (i+1) - s i) * m i +
      (w (s i) + w (s (i+1))) * Real.sqrt ((m i : ℝ) - 1/4))) + 43/20)^3

/-- A coarse surface lower bound, uniform over all sizes and packings. -/
def H2 : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fin 3 → ℝ), Packing x →
    43 * (n : ℤ)^2 ≤ 2 * (6*(n:ℤ)-contacts x)^3

/-- A unit sphere centred off the FCC lattice contains at most three
lattice sites. There is no exclusion condition on its interior. -/
def H3 : Prop :=
  let F : Set (Fin 3 → ℝ) := {y | ∃ z : Fin 3 → ℤ, Even (z 0+z 1+z 2) ∧
    ∀ i, y i = z i / Real.sqrt 2}
  ∀ x ∉ F, ∃ S : Finset (Fin 3 → ℝ), S.card ≤ 3 ∧ ∀ z ∈ F, sqDist x z = 1 → z ∈ S

/-- The outstanding geometric comparison. The first constraint selects
the least populated minimizer. For a nonempty fragment T in any realization
at that same contact count, e counts its own contacts and b counts the cut.
In particular singleton cuts have size at least six for r greater than three.
The last constraint applies when T consists of precisely the non-FCC sites.
The conclusion allows any sequence of positive layer populations. -/
def H4 : Prop :=
  let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
  let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
  let F : Set (Fin 3 → ℝ) := {y | ∃ z : Fin 3 → ℤ, Even (z 0+z 1+z 2) ∧
    ∀ i, y i = z i / Real.sqrt 2}
  let P := fun (r n C : ℕ) => (r:ℤ)*(6*(n:ℤ)-C)-3*n
  ∃ R : ℕ, ∀ r ≥ R, ∀ n ≤ nk (r+1), 43*r^3 < 54*n →
    ∀ C : ℕ, (∃ x : Fin n → Fin 3 → ℝ, Packing x ∧ contacts x = C) →
    (∀ q ≤ nk (r+1), ∀ y : Fin q → Fin 3 → ℝ, Packing y →
      P r n C ≤ P r q (contacts y) ∧ (q < n → P r n C < P r q (contacts y))) →
    (∀ y : Fin n → Fin 3 → ℝ, Packing y → contacts y = C →
      ∀ T : Finset (Fin n), 0 < T.card →
      let m := T.card
      let e := contacts (fun i : Fin T.card => y (T.orderEmbOfFin rfl i))
      let b := ∑ i ∈ T, (Tᶜ.filter fun j => sqDist (y i) (y j) = 1).card
      (6*r-3)*m < r*(e+b) ∧
      43*r^3*m^2 < 2*(3*m+r*b)^3 ∧
      ((∀ i, i ∉ T ↔ y i ∈ F) → (3*r-3)*m < r*e)) →
    ∃ (h : ℕ) (m : ℕ → ℕ), (∀ i < h, 0 < m i) ∧ (∑ i ∈ range h, m i) = n ∧
      ∀ s : ℕ → ℝ, s 0 = -3/2 → s h = 3/2 → (∀ i ≤ h, |s i| ≤ 3/2) →
      (∑ i ∈ range h, ((s (i+1) - s i) * m i +
        (w (s i) + w (s (i+1))) * Real.sqrt ((m i : ℝ) - 1/4))) ≤
          6*(n:ℝ)-C+13/80

lemma least (N : ℕ) (D : ℕ → ℤ → Prop) (hne : ∃ t, D N t)
    (hb : ∀ n ≤ N, ∀ t, D n t → -(3*(N:ℤ)) ≤ t) :
    ∃ n ≤ N, ∃ t, D n t ∧ ∀ m ≤ N, ∀ u, D m u → t ≤ u ∧ (m < n → t < u) := by
  let S : Set ℤ := {t | ∃ n ≤ N, D n t}
  let T : Set ℕ := {n | n ≤ N ∧ D n (sInf S)}
  have hs : S.Nonempty := by
    obtain ⟨t,ht⟩ := hne
    exact ⟨t,N,le_rfl,ht⟩
  have hl : BddBelow S := by
    refine ⟨-(3*(N:ℤ)),?_⟩
    rintro t ⟨n,hn,ht⟩
    exact hb n hn t ht
  have ht : T.Nonempty := Int.csInf_mem hs hl
  obtain ⟨hn,hD⟩ := Nat.sInf_mem ht
  refine ⟨sInf T,hn,sInf S,hD,?_⟩
  intro m hm u hu
  have he : sInf S ≤ u := csInf_le hl ⟨m,hm,hu⟩
  refine ⟨he,?_⟩
  intro hm'
  exact he.lt_of_ne (fun eq => hm'.not_ge (Nat.sInf_le (show m ∈ T from ⟨hm,eq.symm ▸ hu⟩)))

lemma nonneg (h : H2) {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x) :
    0 ≤ 6*(n:ℤ)-contacts x := by
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.le_iff_le.mp
  have hh := h n x hp
  nlinarith only [hh,sq_nonneg (n:ℤ)]

lemma large {r n : ℕ} (z : ℤ) (hr : 4 ≤ r) (hz : 0 ≤ z)
    (hd : 43 * (n:ℤ)^2 ≤ 2*z^3) (he : (r:ℤ)*z-3*n < 0) :
    43*r^3 < 54*n ∧ 38 ≤ n := by
  have ht : (r:ℤ)*z < 3*n := by omega
  have hp : (0:ℤ) < n := by nlinarith only [ht,mul_nonneg (Int.natCast_nonneg r) hz]
  have hu := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow ht
  have hv := mul_le_mul_of_nonneg_left hd (show 0 ≤ (r:ℤ)^3 by positivity)
  have hh : 43*(r:ℤ)^3 < 54*n := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (n:ℤ))
    linarith only [hu,hv]
  have hh' : 43*r^3 < 54*n := by exact_mod_cast hh
  have h4 : 4^3 ≤ r^3 := Nat.pow_le_pow_left hr _
  omega

section
variable {n : ℕ}

lemma flip (u v : Fin 3 → ℝ) : sqDist u v = sqDist v u :=
  sum_congr rfl fun i _ => sub_sq_comm (u i) (v i)

lemma degree_sum (x : Fin n → Fin 3 → ℝ) :
    ∑ i, (univ.filter fun j => sqDist (x i) (x j) = 1).card = 2 * contacts x := by
  let a (i j : Fin n) : ℕ := if i < j ∧ sqDist (x i) (x j) = 1 then 1 else 0
  let E := (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ sqDist (x p.1) (x p.2) = 1
  have he : contacts x = E.card := by
    rw [contacts, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [E]
  have hc : contacts x = ∑ i, ∑ j, a i j := by
    rw [he]
    unfold E
    rw [card_filter, Fintype.sum_prod_type]
  have point (i j : Fin n) :
      (if sqDist (x i) (x j) = 1 then 1 else 0 : ℕ) = a i j + a j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [a, h, h.not_gt]
    · subst j
      simp [a, sqDist]
    · simp [a, h, h.not_gt, flip (x j) (x i)]
  simp only [card_filter, point, sum_add_distrib, hc, two_mul]
  congr 1
  exact sum_comm

lemma partial_pack (x : Fin n → Fin 3 → ℝ) (hp : Packing x) (s : Finset (Fin n)) :
    Packing (fun i : Fin s.card => x (s.orderEmbOfFin rfl i)) :=
  fun _ _ h => hp _ _ fun eq => h ((s.orderEmbOfFin rfl).injective eq)

lemma sum_index (s : Finset (Fin n)) (f : Fin n → ℕ) :
    ∑ i : Fin s.card, f (s.orderEmbOfFin rfl i) = ∑ i ∈ s, f i := by
  refine sum_bij (fun i _ => s.orderEmbOfFin rfl i) ?_ ?_ ?_ ?_
  · exact fun i _ => s.orderEmbOfFin_mem rfl i
  · exact fun _ _ _ _ h => (s.orderEmbOfFin rfl).injective h
  · intro j hj
    have hu : j ∈ Set.range (s.orderEmbOfFin rfl) := by simpa using hj
    obtain ⟨i,hi⟩ := hu
    exact ⟨i,mem_univ _,hi⟩
  · exact fun _ _ => rfl

lemma partition_contacts (x : Fin n → Fin 3 → ℝ) (s : Finset (Fin n)) :
    contacts x = contacts (fun i : Fin s.card => x (s.orderEmbOfFin rfl i)) +
      contacts (fun i : Fin sᶜ.card => x (sᶜ.orderEmbOfFin rfl i)) +
      ∑ i ∈ s, (sᶜ.filter fun j => sqDist (x i) (x j) = 1).card := by
  let e (i j : Fin n) : ℕ := if sqDist (x i) (x j) = 1 then 1 else 0
  let b := fun u v : Finset (Fin n) => ∑ i ∈ u, ∑ j ∈ v, e i j
  have he : b univ univ = 2*contacts x := by
    simpa only [b,card_filter,e] using degree_sum x
  have hm (t : Finset (Fin n)) : b t t =
      2*contacts (fun i : Fin t.card => x (t.orderEmbOfFin rfl i)) := by
    rw [← degree_sum]
    simp only [card_filter]
    change b t t = ∑ i : Fin t.card, ∑ j : Fin t.card, e (t.orderEmbOfFin rfl i) (t.orderEmbOfFin rfl j)
    simp_rw [sum_index t (e _)]
    exact (sum_index t fun i => ∑ j ∈ t, e i j).symm
  have hf : b sᶜ s = b s sᶜ := by
    unfold b
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold e; rw [flip]
  have h (t) : b t univ = b t s + b t sᶜ := by
    unfold b
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_add_sum_compl s (e i)).symm
  have hh : b univ univ = b s univ + b sᶜ univ := (sum_add_sum_compl s _).symm
  rw [he,h,h,hf,hm,hm] at hh
  have hc : b s sᶜ = ∑ i ∈ s, (sᶜ.filter fun j => sqDist (x i) (x j) = 1).card := by
    simp only [b,e,card_filter]
  rw [hc] at hh
  omega
end

lemma cut_arithmetic {r n m q C e b t : ℕ} (hr : 4 ≤ r)
    (hn : m+q=n) (hc : C=e+t+b)
    (he : 43*(m:ℤ)^2 ≤ 2*(6*(m:ℤ)-e)^3)
    (ht : (r:ℤ)*(6*(n:ℤ)-C)-3*n < (r:ℤ)*(6*(q:ℤ)-t)-3*q) :
    (6*r-3)*m < r*(e+b) ∧ 43*r^3*m^2 < 2*(3*m+r*b)^3 ∧
      (b ≤ 3*m → (3*r-3)*m < r*e) := by
  rw [← hn,hc] at ht
  push_cast at ht
  have hd : (r:ℤ)*(6*(m:ℤ)-e) < 3*m+(r:ℤ)*b := by linarith only [ht]
  have h1 : (6*(r:ℤ)-3)*m < (r:ℤ)*(e+(b:ℤ)) := by linarith only [hd]
  have h2 : 43*(r:ℤ)^3*(m:ℤ)^2 < 2*(3*(m:ℤ)+(r:ℤ)*b)^3 := by
    have hh := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow hd
    linarith only [hh,mul_le_mul_of_nonneg_left he (show 0 ≤ (r:ℤ)^3 by positivity)]
  have g1 : 3 ≤ 6*r := by omega
  have g2 : 3 ≤ 3*r := by omega
  refine ⟨?_,by exact_mod_cast h2,?_⟩
  · zify [g1]
    exact h1
  · intro hb
    have hb' : (b:ℤ) ≤ 3*m := by exact_mod_cast hb
    zify [g2]
    linarith only [hd,mul_le_mul_of_nonneg_left hb' (Int.natCast_nonneg r)]

lemma order_formula (r : ℕ) :
    nk (r+1) = 16*r^3+15*r^2+6*r+1 := by
  have eq : (16 : ℤ) * ((r : ℤ)+1)^3 - 33 * ((r : ℤ)+1)^2 + 24*((r : ℤ)+1) - 6 =
      ((16*r^3+15*r^2+6*r+1 : ℕ) : ℤ) := by push_cast; ring
  unfold nk
  rw [Nat.cast_add,Nat.cast_one,eq,Int.toNat_natCast]

lemma scale {p N a b : ℝ} (hp : 0 < p) (hN : p ≤ N)
    (ha : 432*p^2 ≤ a^3) (hb : b^3 < 432*N^2) : b*p < a*N := by
  have hn := hp.trans_le hN
  apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.lt_iff_lt.mp
  rw [mul_pow,mul_pow]
  calc
    _ < 432*N^2*p^3 := mul_lt_mul_of_pos_right hb (by positivity)
    _ ≤ 432*p^2*N^3 := by
      linarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ 432*p^2*N^2 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)

/-- Integrality recovers the full integer bound even when the profile
has 13/80 more loss than the chosen minimizer. -/
lemma round_transfer {r n C J : ℕ} (hr : 4 ≤ r) (hn : 38 ≤ n) (hu : n ≤ nk (r+1))
    (h : 432*(n:ℝ)^2 ≤ (6*(n:ℝ)-C+37/16)^3)
    (hmin : (r:ℤ)*(6*(n:ℤ)-C)-3*n ≤ (r:ℤ)*(6*(nk (r+1):ℤ)-J)-3*nk (r+1)) :
    (J:ℤ) ≤ 6*(nk (r+1):ℤ)-6*(8*((r+1:ℕ):ℤ)^2-11*(r+1:ℕ)+4) := by
  let B : ℝ := 48*(r:ℝ)^2+30*r+6
  let N := (nk (r+1):ℝ)
  have he : N = 16*(r:ℝ)^3+15*r^2+6*r+1 := by
    unfold N
    rw [order_formula]
    push_cast
    rfl
  have h0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (n:ℝ) ≤ N := by unfold N; exact_mod_cast hu
  have hN := hp.trans_le hm
  have hv : (B+21/16)^3 < 432*N^2 := by
    rw [← sub_pos,he]
    unfold B
    have eq : 432*(16*(r : ℝ)^3+15*r^2+6*r+1)^2 - (48*(r : ℝ)^2+30*r+6+21/16)^3 =
      27 * (212992*(r : ℝ)^3 + 162048*r^2 + 56352*r + 6217)/4096 := by ring
    rw [eq]
    positivity
  have hs := scale hp hm h hv
  have hb : (B+21/16)*r ≤ 3*N := by
    rw [he]
    unfold B
    linarith only [h0,sq_nonneg (r:ℝ)]
  have hx : (r:ℝ)*(6*(n:ℝ)-C)-3*n ≤ (r:ℝ)*(6*N-J)-3*N := by
    unfold N
    exact_mod_cast hmin
  have hl : B-1 < 6*N-J := by
    apply lt_of_mul_lt_mul_right _ hN.le
    apply lt_of_mul_lt_mul_right _ h0.le
    linarith only [mul_lt_mul_of_pos_right hs h0,
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_right hx hN.le]
  have hw : (48*(r:ℤ)^2+30*r+6)-1 < 6*(nk (r+1):ℤ)-J := by
    unfold B N at hl
    exact_mod_cast hl
  push_cast
  linarith

lemma fcc_cut (h3 : H3) {n : ℕ} (x : Fin n → Fin 3 → ℝ) (hp : Packing x)
    (T : Finset (Fin n)) :
    let F : Set (Fin 3 → ℝ) := {y | ∃ z : Fin 3 → ℤ, Even (z 0+z 1+z 2) ∧
      ∀ i, y i = z i / Real.sqrt 2}
    (∀ i, i ∉ T ↔ x i ∈ F) →
      (∑ i ∈ T, (Tᶜ.filter fun j => sqDist (x i) (x j) = 1).card) ≤ 3*T.card := by
  classical
  intro F hc
  have hinj : Function.Injective x := by
    intro i j h
    by_contra he
    have := hp i j he
    simp [h,sqDist] at this
    norm_num at this
  calc
    _ ≤ ∑ _i ∈ T, 3 := by
      refine sum_le_sum ?_
      intro i hi
      obtain ⟨S,hS,h⟩ := h3 (x i) (fun h => (hc i).mpr h hi)
      let U := Tᶜ.filter fun j => sqDist (x i) (x j) = 1
      have hU : U.image x ⊆ S := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact h _ ((hc j).mp (mem_compl.mp (mem_filter.mp hj).1)) (mem_filter.mp hj).2
      have hh := (card_le_card hU).trans hS
      rw [card_image_of_injective U hinj] at hh
      exact hh
    _ = _ := by simp [Nat.mul_comm]

lemma charge (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    let P := fun (r n C : ℕ) => (r:ℤ)*(6*(n:ℤ)-C)-3*n
    ∃ R : ℕ, ∀ r ≥ R, 4 ≤ r → ∀ n ≤ nk (r+1), 43*r^3 < 54*n → 38 ≤ n →
      ∀ x : Fin n → Fin 3 → ℝ, Packing x →
      (∀ q ≤ nk (r+1), ∀ y : Fin q → Fin 3 → ℝ, Packing y →
        P r n (contacts x) ≤ P r q (contacts y) ∧ (q < n → P r n (contacts x) < P r q (contacts y))) →
      432*(n:ℝ)^2 ≤ (6*(n:ℝ)-contacts x+37/16)^3 := by
  intro P
  obtain ⟨R,hR⟩ := h4
  refine ⟨R,?_⟩
  intro r hr hr' n hn hl h38 x hp hs
  have h := hR r hr n hn hl (contacts x) ⟨x,hp,rfl⟩ hs
  suffices hh : ∃ (h : ℕ) (m : ℕ → ℕ), (∀ i < h, 0 < m i) ∧ (∑ i ∈ range h, m i) = n ∧
      ∀ s : ℕ → ℝ, s 0 = -3/2 → s h = 3/2 → (∀ i ≤ h, |s i| ≤ 3/2) →
      let A := fun s : ℝ => 1 + min (1/2) (1+s) - s/3
      let w := fun s => Real.sqrt (6*A s*A (-s) - 3/2*((A s)^2+(A (-s))^2))
      (∑ i ∈ range h, ((s (i+1) - s i) * m i +
        (w (s i) + w (s (i+1))) * Real.sqrt ((m i : ℝ) - 1/4))) ≤
          6*(n:ℝ)-contacts x+13/80 by
    obtain ⟨k,m,hm,he,hu⟩ := hh
    obtain ⟨s,h0,hk,hb,hw⟩ := h1 _ h38 _ m hm he
    refine hw.trans ((show Odd 3 from ⟨1,rfl⟩).strictMono_pow.monotone ?_)
    have hv := hu s h0 hk hb
    dsimp only at hv
    linarith only [hv]
  apply h
  intro y hy he T ht
  have hc : T.card + Tᶜ.card = n := by simp
  have hsm : Tᶜ.card < n := by omega
  have hu := (hs _ (hsm.le.trans hn) _ (partial_pack y hy Tᶜ)).2 hsm
  have hh := cut_arithmetic hr' hc (he.symm.trans (partition_contacts y T))
    (h2 _ _ (partial_pack y hy T)) hu
  exact ⟨hh.1,hh.2.1,fun hf => hh.2.2 (fcc_cut h3 y hy T hf)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_truncated_octahedron_clusters_most_contacts_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨R,hR⟩ := charge h1 h2 h3 h4
  refine ⟨max R 4 + 1,?_⟩
  intro k hk hk' x hp
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hr : 4 ≤ r := by omega
  let N := nk (r+1)
  let D := fun n : ℕ => fun t : ℤ =>
    ∃ y : Fin n → Fin 3 → ℝ, Packing y ∧ (r:ℤ)*(6*(n:ℤ)-contacts y)-3*n = t
  have hb : ∀ n ≤ N, ∀ t, D n t → -(3*(N:ℤ)) ≤ t := by
    rintro n hn t ⟨y,hy,rfl⟩
    have hh := mul_nonneg (Int.natCast_nonneg r) (nonneg h2 y hy)
    omega
  obtain ⟨n,hn,t,⟨y,hy,rfl⟩,hmin⟩ := least N D ⟨_,x,hp,rfl⟩ hb
  have hbest := (hmin _ le_rfl _ ⟨x,hp,rfl⟩).1
  by_contra! hbad
  have hneg : (r:ℤ)*(6*(n:ℤ)-contacts y)-3*n < 0 := by
    refine hbest.trans_lt ?_
    have he : (N:ℤ) = 16*(r:ℤ)^3 + 15*(r:ℤ)^2 + 6*r + 1 := by
      unfold N
      rw [order_formula]
      push_cast
      rfl
    change 6*(N:ℤ)-6*(8*((r+1:ℕ):ℤ)^2-11*(r+1:ℕ)+4) < _ at hbad
    push_cast at hbad
    linarith only [he,mul_lt_mul_of_pos_left hbad (show (0:ℤ) < r by omega),
      sq_nonneg (r:ℤ),Int.natCast_nonneg r]
  obtain ⟨hl,h38⟩ := large _ hr (nonneg h2 y hy) (h2 _ _ hy) hneg
  have hs := hR r (by omega) hr n hn hl h38 y hy (fun q hq z hz => hmin q hq _ ⟨z,hz,rfl⟩)
  exact hbad.not_ge (round_transfer hr h38 hn hs hbest)

end OMA.R_truncated_octahedron_clusters_most_contacts_R1_H1_R1
