import OMAStatements.S_oeis_a015134_c2

-- Reduction oeis-a015134-c2.R1 of A015134: Consider Fibonacci-type sequences b(0)=X, b(1)=Y, b(k)=b(k-1)+b(k-2) mod n; all are periodic; sequence gives number of distinct pe
-- Credit: @king-p3nguin
-- Source: https://oeis.org/A015134 (Stephen Bartell, 2023-08-20 and 2024-08-16)
-- The only remaining hypotheses are prime-square nondivisibilities at p-1 and p+1.
-- All twelve formulas of 2023 and the six named cases of 2024 hold unconditionally.
-- The arbitrary-prime formulas below 100 also hold unconditionally.
-- The earlier desk discussion by @Williamwzy18 points out the Wall-Sun-Sun obstruction.
-- The proof below goes in the other direction, from its absence to the cycle counts.

namespace OMA.R_oeis_a015134_c2_R1

open OMA.S_oeis_a015134_c2 Finset Function

/- A point on a cycle of length t has weight 1/t. Show first that the finite
image in the statement contains exactly its whole cycle. Each fiber of the
map to orbits then has total weight one. -/

lemma step_closed {m : ℕ} (hm : 0 < m) :
    Set.MapsTo (step m) (↑(range m ×ˢ range m)) (↑(range m ×ˢ range m)) := by
  intro v hv
  simp only [mem_coe, mem_product, mem_range] at hv ⊢
  exact ⟨hv.2, Nat.mod_lt _ hm⟩

lemma all_periodic {m : ℕ} (hm : 0 < m) {v : ℕ × ℕ} (hv : v ∈ range m ×ˢ range m) :
    v ∈ periodicPts (step m) := by
  let f : ↥(range m ×ˢ range m) → ↥(range m ×ˢ range m) :=
    fun x => ⟨step m x.val, step_closed hm x.property⟩
  have hi : Injective f := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have h' : step m x = step m y := congrArg Subtype.val h
    simp only [mem_product, mem_range] at hx hy
    simp only [step, Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext
      ((Nat.ModEq.add_right_cancel (show x.2 ≡ y.2 [MOD m] from by rw [h'.1]) h'.2).eq_of_lt_of_lt
        hx.1 hy.1) h'.1)
  have hsem : Semiconj Subtype.val f (step m) := fun _ => rfl
  exact hsem.mapsTo_periodicPts (hi.mem_periodicPts ⟨v,hv⟩)

lemma orbit_facts {m : ℕ} (hm : 0 < m) {v : ℕ × ℕ} (hv : v ∈ range m ×ˢ range m) :
    (orbit m v).card = minimalPeriod (step m) v ∧
    ∀ w, w ∈ orbit m v ↔ ∃ n, (step m)^[n] v = w := by
  let f := step m
  let d := minimalPeriod f v
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts (all_periodic hm hv)
  have hcl : ∀ n, f^[n] v ∈ range m ×ˢ range m :=
    fun n => (step_closed hm).iterate n hv
  have hi : Set.InjOn (fun n => f^[n] v) ↑(range d) :=
    fun _ hx _ hy h => iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hx) (mem_range.mp hy) |>.mp h
  have hb : d ≤ m * m := by
    simpa only [card_product, card_range] using
      card_le_card_of_injOn (s := range d) (t := range m ×ˢ range m)
        (fun n => f^[n] v) (fun n _ => hcl n) hi
  have hs (b : ℕ) (hb' : d ≤ b) (w : ℕ × ℕ) :
      w ∈ (range b).image (fun k => f^[k] v) ↔ ∃ n, f^[n] v = w := by
    rw [mem_image]
    exact ⟨fun ⟨k,_,hk⟩ => ⟨k,hk⟩, fun ⟨k,hk⟩ =>
      ⟨k % d, mem_range.mpr ((Nat.mod_lt _ hd).trans_le hb'),
       iterate_mod_minimalPeriod_eq.trans hk⟩⟩
  refine ⟨?_, hs _ hb⟩
  have he : orbit m v = (range d).image (fun k => f^[k] v) := by
    ext w
    exact (hs _ hb w).trans (hs _ le_rfl w).symm
  rw [he, card_image_of_injOn hi, card_range]

lemma a_as_sum {m : ℕ} (hm : 0 < m) :
    (a m : ℚ) = ∑ x ∈ range m, ∑ y ∈ range m,
      (minimalPeriod (step m) (x % m, y % m) : ℚ)⁻¹ := by
  let S := range m ×ˢ range m
  let w := fun v : ℕ × ℕ => (minimalPeriod (step m) v : ℚ)⁻¹
  have hs : ∑ v ∈ S, w v = ∑ x ∈ range m, ∑ y ∈ range m,
      (minimalPeriod (step m) (x % m, y % m) : ℚ)⁻¹ := by
    unfold S
    rw [sum_product]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)]
  rw [← hs, ← sum_fiberwise_of_maps_to
    (show ∀ v ∈ S, orbit m v ∈ S.image (orbit m) from fun _ hv => mem_image_of_mem _ hv)]
  change ((S.image (orbit m)).card : ℚ) = _
  conv_lhs => rw [← mul_one (((S.image (orbit m)).card) : ℚ), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro o ho
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
  have hp := all_periodic hm hv
  obtain ⟨hc,ho'⟩ := orbit_facts hm hv
  have hf : (S.filter fun u => orbit m u = orbit m v) = orbit m v := by
    ext u
    rw [mem_filter]
    constructor
    · rintro ⟨hu,he⟩
      rw [← he]
      exact ((orbit_facts hm hu).2 u).mpr ⟨0,rfl⟩
    · intro h
      obtain ⟨k,rfl⟩ := (ho' _).mp h
      have hu := (step_closed hm).iterate k hv
      refine ⟨hu,?_⟩
      ext z
      rw [(orbit_facts hm hu).2, ho', ← mem_periodicOrbit_iff hp,
        ← mem_periodicOrbit_iff ((all_periodic hm hu)), periodicOrbit_apply_iterate_eq hp]
  rw [hf]
  have hw : ∀ u ∈ orbit m v, w u = w v := by
    intro u hu
    obtain ⟨k,rfl⟩ := (ho' _).mp hu
    simp only [w, minimalPeriod_apply_iterate hp]
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, hc]
  exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (minimalPeriod_pos_of_mem_periodicPts hp).ne')).symm

/- Use step 0 for the unreduced Fibonacci map. Scaling gives the periods of
imprimitive points, and the Chinese remainder theorem gives the lcm rule. -/

lemma step_zero_mod (m : ℕ) :
    Semiconj (fun v : ℕ × ℕ => (v.1 % m, v.2 % m)) (step 0) (step m) := by
  intro v
  simp only [step, Nat.mod_zero, ← Nat.add_mod]

lemma return_iff (m t : ℕ) (v : ℕ × ℕ) :
    minimalPeriod (step m) (v.1 % m, v.2 % m) ∣ t ↔
    ((step 0)^[t] v).1 ≡ v.1 [MOD m] ∧ ((step 0)^[t] v).2 ≡ v.2 [MOD m] := by
  rw [← isPeriodicPt_iff_minimalPeriod_dvd]
  change (step m)^[t] (v.1 % m, v.2 % m) = _ ↔ _
  rw [← (step_zero_mod m).iterate_right t v]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

lemma period_pos {m : ℕ} (hm : 0 < m) (v : ℕ × ℕ) :
    0 < minimalPeriod (step m) (v.1 % m, v.2 % m) :=
  minimalPeriod_pos_of_mem_periodicPts (all_periodic hm
    (mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hm)⟩))

lemma period_mono {m n : ℕ} (h : m ∣ n) (v : ℕ × ℕ) :
    minimalPeriod (step m) (v.1 % m, v.2 % m) ∣ minimalPeriod (step n) (v.1 % n, v.2 % n) := by
  let t := minimalPeriod (step n) (v.1 % n, v.2 % n)
  obtain ⟨h₁,h₂⟩ := (return_iff n t v).mp dvd_rfl
  exact (return_iff m t v).mpr ⟨h₁.of_dvd h,h₂.of_dvd h⟩

lemma step_zero_scale (p : ℕ) :
    Semiconj (fun v : ℕ × ℕ => (p * v.1,p * v.2)) (step 0) (step 0) := by
  intro v
  simp [step, Nat.mul_add]

lemma period_scale {p : ℕ} (hp : 0 < p) (m x y : ℕ) :
    minimalPeriod (step (p*m)) (p*x % (p*m), p*y % (p*m)) =
      minimalPeriod (step m) (x % m,y % m) := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  rw [isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_iff_minimalPeriod_dvd,
      return_iff _ _ (p*x,p*y),return_iff _ _ (x,y),
      ← (step_zero_scale p).iterate_right k (x,y)]
  simp only [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_right_inj hp.ne']

lemma period_coprime {m n : ℕ} (h : m.Coprime n) (v : ℕ × ℕ) :
    minimalPeriod (step (m*n)) (v.1 % (m*n),v.2 % (m*n)) =
      Nat.lcm (minimalPeriod (step m) (v.1 % m,v.2 % m))
        (minimalPeriod (step n) (v.1 % n,v.2 % n)) := by
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (period_mono (dvd_mul_right _ _) v)
    (period_mono (dvd_mul_left _ _) v))
  generalize ht : Nat.lcm _ _ = t
  have ha := (return_iff m t v).mp (ht ▸ Nat.dvd_lcm_left _ _)
  have hb := (return_iff n t v).mp (ht ▸ Nat.dvd_lcm_right _ _)
  refine (return_iff _ _ _).mpr ⟨?_,?_⟩
  · exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨ha.1,hb.1⟩
  · exact (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨ha.2,hb.2⟩

lemma lcm_grows {p d a b : ℕ} (hp : p.Prime) (h : ¬ p ∣ d)
    (hbd : b ∣ d * a) : Nat.lcm b (p*a) = p * Nat.lcm b a := by
  have ht : Nat.lcm b a ∣ d * a := Nat.lcm_dvd hbd (dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := Nat.dvd_lcm_right b a
  by_cases ha : a = 0
  · simp [ha]
  have hc : Nat.Coprime u p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpu
    apply h
    rw [hu, mul_comm d] at ht
    exact dvd_trans hpu (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha) ht)
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _)
      (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _))
  · have hsub : Nat.lcm b a ∣ Nat.lcm b (p*a) :=
      Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _))
    obtain ⟨r,hr⟩ := Nat.dvd_lcm_right b (p*a)
    rw [hu,hr,mul_comm p a,mul_assoc] at hsub ⊢
    have hupr := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero ha) hsub
    have hur : u ∣ r := hc.dvd_of_dvd_mul_left hupr
    rw [← mul_assoc, mul_comm p a, mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hur)

/- Subtract the contribution of pairs with both coordinates divisible by p.
When the period grows by p, the p² lifts of each residue pair together
give the recurrence for successive differences. -/

lemma sum_blocks (p n : ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ range (p*n), f x = ∑ i ∈ range n, ∑ j ∈ range p, f (p*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma sum_multiples {p : ℕ} (hp : 0 < p) (n : ℕ) (f : ℕ → ℚ) :
    (∑ x ∈ range (p*n), if p ∣ x then f x else 0) = ∑ i ∈ range n, f (p*i) := by
  rw [sum_blocks]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp), add_zero, if_pos (dvd_mul_right p i)]
  intro j hj hj0
  rw [if_neg]
  exact fun h => hj0 (Nat.eq_zero_of_dvd_of_lt
    ((Nat.dvd_add_right (dvd_mul_right p i)).mp h) (mem_range.mp hj))

lemma sum_repeated (p n : ℕ) (f : ℕ → ℚ) :
    ∑ x ∈ range (p*n), f (x % n) = (p : ℚ) * ∑ i ∈ range n, f i := by
  rw [Nat.mul_comm, sum_blocks]
  have he : ∀ i ∈ range p, (∑ j ∈ range n, f ((n*i+j) % n)) = ∑ j ∈ range n, f j := by
    intro i _
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_range]

lemma sum_repeated_sq (p n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ x ∈ range (p*n), ∑ y ∈ range (p*n), f (x % n) (y % n)) =
    (p : ℚ)^2 * ∑ x ∈ range n, ∑ y ∈ range n, f x y := by
  simp_rw [sum_repeated p n (f _)]
  rw [← mul_sum, sum_repeated p n (fun x => ∑ y ∈ range n, f x y), sq, mul_assoc]

lemma primitive_sum {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    (a (p*n) : ℚ) - (a n : ℚ) =
      ∑ x ∈ range (p*n), ∑ y ∈ range (p*n),
        if p ∣ x ∧ p ∣ y then (0 : ℚ)
        else (minimalPeriod (step (p*n)) (x % (p*n), y % (p*n)) : ℚ)⁻¹ := by
  let f := fun x y : ℕ => (minimalPeriod (step (p*n)) (x % (p*n),y % (p*n)) : ℚ)⁻¹
  have hmul :
      (∑ x ∈ range (p*n), ∑ y ∈ range (p*n), if p ∣ x ∧ p ∣ y then f x y else 0) =
      (a n : ℚ) := by
    rw [a_as_sum hn]
    have he (x : ℕ) : (∑ y ∈ range (p*n), if p ∣ x ∧ p ∣ y then f x y else 0) =
        if p ∣ x then ∑ j ∈ range n, f x (p*j) else 0 := by
      by_cases hx : p ∣ x
      · simp only [hx, true_and, if_true]
        exact sum_multiples hp n (f x)
      · simp [hx]
    simp_rw [he]
    rw [sum_multiples hp n (fun x => ∑ j ∈ range n, f x (p*j))]
    simp only [f, period_scale hp]
  rw [a_as_sum (Nat.mul_pos hp hn), ← hmul, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp [f]

lemma diff_recurrence {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hl : ∀ v : ℕ × ℕ, ¬ (p ∣ v.1 ∧ p ∣ v.2) →
      minimalPeriod (step (p*(p*n))) (v.1 % (p*(p*n)), v.2 % (p*(p*n))) =
        p * minimalPeriod (step (p*n)) (v.1 % (p*n), v.2 % (p*n))) :
    (a (p*(p*n)) : ℚ) - (a (p*n) : ℚ) = p * ((a (p*n) : ℚ) - (a n : ℚ)) := by
  let m := p*n
  let f := fun x y : ℕ => if p ∣ x ∧ p ∣ y then (0 : ℚ)
      else (minimalPeriod (step m) (x % m,y % m) : ℚ)⁻¹
  have hm : ∀ x : ℕ, p ∣ x % m ↔ p ∣ x := fun x => by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (show p ∣ m from dvd_mul_right _ _),
      ← Nat.dvd_iff_mod_eq_zero]
  have he (x y : ℕ) :
      (if p ∣ x ∧ p ∣ y then (0 : ℚ) else
        (minimalPeriod (step (p*m)) (x % (p*m), y % (p*m)) : ℚ)⁻¹) =
      (p : ℚ)⁻¹ * f (x % m) (y % m) := by
    simp only [f, hm, Nat.mod_mod]
    split
    · simp
    · next h =>
      rw [hl (x,y) h, Nat.cast_mul, mul_inv]
  rw [primitive_sum hp (Nat.mul_pos hp hn), primitive_sum hp hn]
  change (∑ x ∈ range (p*m), ∑ y ∈ range (p*m), if p ∣ x ∧ p ∣ y then (0 : ℚ)
    else (minimalPeriod (step (p*m)) (x % (p*m), y % (p*m)) : ℚ)⁻¹) =
    (p : ℚ) * ∑ x ∈ range m, ∑ y ∈ range m, f x y
  simp_rw [he, ← mul_sum]
  rw [sum_repeated_sq, ← mul_assoc, sq, inv_mul_cancel_left₀ (by positivity : (p : ℚ) ≠ 0)]

/- Write T for the unreduced map. If T^d v = v + m w and T^d is the identity
modulo b, expand (T^d)^p v through the quadratic term. Its coefficient
is divisible by p² for b = p with p odd, or b = 4 with p = 2. -/

lemma linear_T (k : ℕ) (u v : ℕ × ℕ) (c : ℕ) :
    (step 0)^[k] (u + c • v) = (step 0)^[k] u + c • (step 0)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterate_succ_apply', ih]
    ext <;> simp [step]
    ring

lemma T_ge {d : ℕ} (hd : 2 ≤ d) (v : ℕ × ℕ) :
    v ≤ (step 0)^[d] v := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm, iterate_add_apply, show (step 0)^[2] v =
    (v.1+v.2,v.2+(v.1+v.2)) by simp [step, iterate_succ_apply']]
  clear hd
  induction a with
  | zero =>
    change v.1 ≤ v.1+v.2 ∧ v.2 ≤ v.2+(v.1+v.2)
    omega
  | succ a ih =>
    let w := (step 0)^[a] (v.1+v.2,v.2+(v.1+v.2))
    have hw : w.1 ≤ w.2 := by
      dsimp only [w]
      cases a with
      | zero => simp
      | succ a => simp [iterate_succ_apply',step]
    rw [iterate_succ_apply']
    exact le_trans ih (show w.1 ≤ w.2 ∧ w.2 ≤ (w.1+w.2)%0 from ⟨hw,by simp⟩)

lemma return_shift {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (v : ℕ × ℕ) :
    minimalPeriod (step m) (v.1 % m,v.2 % m) ∣ d ↔
    ∃ w : ℕ × ℕ, (step 0)^[d] v = v + m • w := by
  rw [return_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨x,hx⟩ := (Nat.modEq_iff_exists_eq_add (T_ge hd v).1).mp h₁.symm
    obtain ⟨y,hy⟩ := (Nat.modEq_iff_exists_eq_add (T_ge hd v).2).mp h₂.symm
    exact ⟨(x,y),Prod.ext hx hy⟩
  · rintro ⟨w,hw⟩
    rw [hw]
    constructor <;> simp [Nat.ModEq]

lemma lift_shift {b p m d : ℕ} (hb : p ∣ b) (hc : p*p ∣ p.choose 2 * b)
    (hI : ∀ v : ℕ × ℕ, ∃ w : ℕ × ℕ, (step 0)^[d] v = v + b • w)
    {v w : ℕ × ℕ} (hv : (step 0)^[d] v = v + m • w) :
    ∃ z : ℕ × ℕ, (step 0)^[d*p] v = v + (m*p) • (w + p • z) := by
  obtain ⟨u,hu⟩ := hI w
  obtain ⟨s,hs⟩ := hI u
  have aux (i : ℕ) : ∃ z : ℕ × ℕ,
      (step 0)^[d*i] v = v + m • (i • w + (i.choose 2 * b) • u + (b*b) • z) := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨i.choose 2 • s + (step 0)^[d] z,?_⟩
      rw [Nat.mul_succ, add_comm (d*i), iterate_add_apply, hz, linear_T, hv,
        linear_T, linear_T]
      have hz' : (step 0)^[d] (i • w) = i • (step 0)^[d] w := by
        have h := linear_T d 0 w i
        have h0 : (step 0)^[d] 0 = 0 :=
          (show IsFixedPt (step 0) ((0,0) : ℕ × ℕ) from rfl).isPeriodicPt d
        simpa only [h0, zero_add] using h
      rw [hz',hu,hs,Nat.choose_succ_succ i 1, Nat.choose_one_right]
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,Nat.succ_eq_add_one] <;> ring
  obtain ⟨z,hz⟩ := aux p
  obtain ⟨r,hr⟩ := hc
  obtain ⟨e,he⟩ := Nat.mul_dvd_mul hb hb
  refine ⟨r • u + e • z,?_⟩
  rw [hz,hr,he]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/- If the first return does not persist at the next level, the expansion
shows that this remains true forever. -/

lemma lift_exact {b p m d : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hb : p ∣ b) (hc : p*p ∣ p.choose 2 * b)
    (hd : 2 ≤ d)
    (hI : ∀ v : ℕ × ℕ, minimalPeriod (step b) (v.1 % b,v.2 % b) ∣ d)
    (v : ℕ × ℕ)
    (hv : minimalPeriod (step m) (v.1 % m,v.2 % m) = d)
    (hne : ¬ minimalPeriod (step (m*p)) (v.1 % (m*p),v.2 % (m*p)) ∣ d) :
    minimalPeriod (step (m*p)) (v.1 % (m*p),v.2 % (m*p)) = d*p ∧
    ¬ minimalPeriod (step (m*p*p)) (v.1 % (m*p*p),v.2 % (m*p*p)) ∣ d*p := by
  have hdp : 2 ≤ d*p := hd.trans (Nat.le_mul_of_pos_right d hp.pos)
  obtain ⟨w,hw⟩ := (return_shift hd m v).mp (dvd_of_eq hv)
  obtain ⟨z,hz⟩ := lift_shift hb hc
    (fun x => (return_shift hd b x).mp (hI x)) hw
  constructor
  · have hhi := (return_shift hdp (m*p) v).mpr ⟨_,hz⟩
    have hlo := period_mono (dvd_mul_right m p) v
    rw [hv] at hlo
    obtain ⟨k,hk⟩ := hlo
    rw [hk] at hhi hne ⊢
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left (by omega) hhi) with h|h
    · exact (hne (by rw [h, mul_one])).elim
    · rw [h]
  · intro hh
    obtain ⟨u,hu⟩ := (return_shift hdp (m*p*p) v).mp hh
    rw [hz, mul_smul (m*p) p] at hu
    have he := add_left_cancel hu
    have hmp := Nat.mul_pos hm hp.pos
    have hw₁ : p ∣ w.1 := by
      have he₁ : m*p*(w.1 + p*z.1) = m*p*(p*u.1) := congrArg Prod.fst he
      exact (Nat.dvd_add_left (dvd_mul_right p z.1)).mp
        ⟨u.1,Nat.eq_of_mul_eq_mul_left hmp he₁⟩
    have hw₂ : p ∣ w.2 := by
      have he₂ : m*p*(w.2 + p*z.2) = m*p*(p*u.2) := congrArg Prod.snd he
      exact (Nat.dvd_add_left (dvd_mul_right p z.2)).mp
        ⟨u.2,Nat.eq_of_mul_eq_mul_left hmp he₂⟩
    obtain ⟨a,ha⟩ := hw₁
    obtain ⟨c,hc'⟩ := hw₂
    apply hne
    refine (return_shift hd (m*p) v).mpr ⟨(a,c),?_⟩
    rw [hw, mul_smul, show w = p • ((a,c) : ℕ × ℕ) from Prod.ext ha hc']

lemma lift_all {b p m d : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hb : p ∣ b) (hc : p*p ∣ p.choose 2 * b)
    (hd : 2 ≤ d)
    (hI : ∀ v : ℕ × ℕ, minimalPeriod (step b) (v.1 % b,v.2 % b) ∣ d)
    (v : ℕ × ℕ)
    (hv : minimalPeriod (step m) (v.1 % m,v.2 % m) = d)
    (hne : ¬ minimalPeriod (step (m*p)) (v.1 % (m*p),v.2 % (m*p)) ∣ d)
    (r : ℕ) :
    minimalPeriod (step (m*p^r)) (v.1 % (m*p^r),v.2 % (m*p^r)) = d*p^r := by
  suffices ∀ t : ℕ,
      minimalPeriod (step (m*p^t)) (v.1 % (m*p^t),v.2 % (m*p^t)) = d*p^t ∧
      ¬ minimalPeriod (step (m*p^t*p)) (v.1 % (m*p^t*p),v.2 % (m*p^t*p)) ∣ d*p^t from
    (this r).1
  intro t
  induction t with
  | zero => simpa only [pow_zero, mul_one] using And.intro hv hne
  | succ t ih =>
    have ht : 0 < p^t := pow_pos hp.pos t
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    exact lift_exact hp (Nat.mul_pos hm ht) hb hc
      (hd.trans (Nat.le_mul_of_pos_right d ht))
      (fun x => dvd_mul_of_dvd_left (hI x) _) v ih.1 ih.2

/- Finite certificates for the initial periods and the first lift. -/

lemma T_coeff (t x y : ℕ) :
    (step 0)^[t+1] (x,y) =
    (Nat.fib t*x + Nat.fib (t+1)*y, Nat.fib (t+1)*x + (Nat.fib t+Nat.fib (t+1))*y) := by
  induction t with
  | zero => simp [step]
  | succ t ih =>
    rw [iterate_succ_apply', ih, Nat.fib_add_two]
    ext <;> simp [step]
    ring

lemma linear_return {d : ℕ} (hd : 0 < d) (m x y : ℕ) :
    minimalPeriod (step m) (x%m,y%m) ∣ d ↔
    (Nat.fib (d-1)*(x%m)+Nat.fib d*(y%m))%m = x%m ∧
    (Nat.fib d*(x%m)+(Nat.fib (d-1)+Nat.fib d)*(y%m))%m = y%m := by
  cases d with
  | zero => omega
  | succ t =>
    have h := return_iff m (t+1) (x%m,y%m)
    simp only [Nat.mod_mod, T_coeff, Nat.ModEq] at h
    exact h

lemma period_bound {d : ℕ} (hd : 0 < d) {m : ℕ}
    (ha : Nat.fib (d-1) % m = 1 % m) (hb : Nat.fib d % m = 0) (v : ℕ × ℕ) :
    minimalPeriod (step m) (v.1 % m,v.2 % m) ∣ d := by
  rw [linear_return hd]
  have ha' : Nat.fib (d-1) ≡ 1 [MOD m] := ha
  have hb' : Nat.fib d ≡ 0 [MOD m] := by simpa [Nat.ModEq] using hb
  constructor
  · simpa only [Nat.ModEq,one_mul,zero_mul,add_zero,Nat.mod_mod] using
      ((ha'.mul_right (v.1 % m)).add (hb'.mul_right (v.2 % m)))
  · simpa only [Nat.ModEq,one_mul,zero_mul,add_zero,zero_add,Nat.mod_mod] using
      ((hb'.mul_right (v.1 % m)).add ((ha'.add hb').mul_right (v.2 % m)))

lemma jump_test {p m d : ℕ} (hp : 0 < p) (hm : 0 < m) (hd : 0 < d)
    (ht : ∀ x y : Fin (m*p), ¬ (p ∣ x.val ∧ p ∣ y.val) →
      ¬ ((Nat.fib (d-1)*x.val+Nat.fib d*y.val)%(m*p) = x.val ∧
         (Nat.fib d*x.val+(Nat.fib (d-1)+Nat.fib d)*y.val)%(m*p) = y.val))
    (v : ℕ × ℕ) (hv : ¬ (p ∣ v.1 ∧ p ∣ v.2)) :
    ¬ minimalPeriod (step (m*p)) (v.1 % (m*p), v.2 % (m*p)) ∣ d := by
  have hm' := Nat.mul_pos hm hp
  have hp' : p ∣ m*p := dvd_mul_left _ _
  have he (x : ℕ) : p ∣ x % (m*p) ↔ p ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hp',← Nat.dvd_iff_mod_eq_zero]
  rw [linear_return hd]
  exact ht ⟨_,Nat.mod_lt v.1 hm'⟩ ⟨_,Nat.mod_lt v.2 hm'⟩ (by simpa only [he] using hv)

lemma min_test {p m d : ℕ} (hm : 0 < m) (hpm : p ∣ m)
    (ht : ∀ x y : Fin m, ¬ (p ∣ x.val ∧ p ∣ y.val) →
      ∀ i : Fin d, 0 < i.val → i.val ∣ d →
      ¬ ((Nat.fib (i.val-1)*x.val+Nat.fib i.val*y.val)%m = x.val ∧
         (Nat.fib i.val*x.val+(Nat.fib (i.val-1)+Nat.fib i.val)*y.val)%m = y.val))
    (v : ℕ × ℕ) (hv : ¬ (p ∣ v.1 ∧ p ∣ v.2)) (hd : 0 < d)
    (hr : minimalPeriod (step m) (v.1 % m, v.2 % m) ∣ d) :
    minimalPeriod (step m) (v.1 % m, v.2 % m) = d := by
  have he (x : ℕ) : p ∣ x % m ↔ p ∣ x := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hpm,← Nat.dvd_iff_mod_eq_zero]
  refine (Nat.le_of_dvd hd hr).eq_of_not_lt ?_
  intro hl
  exact ht ⟨_,Nat.mod_lt v.1 hm⟩ ⟨_,Nat.mod_lt v.2 hm⟩ (by simpa only [he] using hv)
    ⟨_,hl⟩ (period_pos hm v) hr ((linear_return (period_pos hm v) m v.1 v.2).mp dvd_rfl)

lemma bound2 (v : ℕ × ℕ) :
    minimalPeriod (step 2) (v.1 % 2,v.2 % 2) ∣ 3 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma base2 (v : ℕ × ℕ) (hv : ¬ (2 ∣ v.1 ∧ 2 ∣ v.2)) :
    minimalPeriod (step 2) (v.1 % 2,v.2 % 2) = 3 :=
  min_test (by decide) (by decide) (by decide +kernel) v hv (by decide) (bound2 v)

lemma bound4 (v : ℕ × ℕ) :
    minimalPeriod (step 4) (v.1 % 4,v.2 % 4) ∣ 6 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma base4 (v : ℕ × ℕ) (hv : ¬ (2 ∣ v.1 ∧ 2 ∣ v.2)) :
    minimalPeriod (step 4) (v.1 % 4,v.2 % 4) = 6 :=
  min_test (by decide) (by decide) (by decide +kernel) v hv (by decide) (bound4 v)

lemma prim4 (v : ℕ × ℕ) (hv : ¬ (2 ∣ v.1 ∧ 2 ∣ v.2)) (r : ℕ) :
    minimalPeriod (step (4*2^r)) (v.1 % (4*2^r),v.2 % (4*2^r)) = 6*2^r :=
  lift_all (b := 4) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    bound4 v (base4 v hv)
    (jump_test (by decide) (by decide) (by decide) (by decide +kernel) v hv) r

lemma bound3 (v : ℕ × ℕ) :
    minimalPeriod (step 3) (v.1 % 3,v.2 % 3) ∣ 8 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma base3 (v : ℕ × ℕ) (hv : ¬ (3 ∣ v.1 ∧ 3 ∣ v.2)) :
    minimalPeriod (step 3) (v.1 % 3,v.2 % 3) = 8 :=
  min_test (by decide) (by decide) (by decide +kernel) v hv (by decide) (bound3 v)

lemma prim3 (v : ℕ × ℕ) (hv : ¬ (3 ∣ v.1 ∧ 3 ∣ v.2)) (r : ℕ) :
    minimalPeriod (step (3*3^r)) (v.1 % (3*3^r),v.2 % (3*3^r)) = 8*3^r :=
  lift_all (b := 3) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    bound3 v (base3 v hv)
    (jump_test (by decide) (by decide) (by decide) (by decide +kernel) v hv) r

lemma bound7 (v : ℕ × ℕ) :
    minimalPeriod (step 7) (v.1 % 7,v.2 % 7) ∣ 16 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma base7 (v : ℕ × ℕ) (hv : ¬ (7 ∣ v.1 ∧ 7 ∣ v.2)) :
    minimalPeriod (step 7) (v.1 % 7,v.2 % 7) = 16 :=
  min_test (by decide) (by decide) (by decide +kernel) v hv (by decide) (bound7 v)

lemma prim7 (v : ℕ × ℕ) (hv : ¬ (7 ∣ v.1 ∧ 7 ∣ v.2)) (r : ℕ) :
    minimalPeriod (step (7*7^r)) (v.1 % (7*7^r),v.2 % (7*7^r)) = 16*7^r :=
  lift_all (b := 7) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    bound7 v (base7 v hv)
    (jump_test (by decide) (by decide) (by decide) (by decide +kernel) v hv) r

/- At 5, primitive pairs can have period 4 as well as 20. The short
cycles become cycles of length 20 at modulus 25. -/

lemma bound5 (v : ℕ × ℕ) :
    minimalPeriod (step 5) (v.1 % 5,v.2 % 5) ∣ 20 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma base5 (v : ℕ × ℕ) (hv : ¬ (5 ∣ v.1 ∧ 5 ∣ v.2)) :
    minimalPeriod (step 5) (v.1 % 5,v.2 % 5) = 4 ∨
    minimalPeriod (step 5) (v.1 % 5,v.2 % 5) = 20 := by
  let t := minimalPeriod (step 5) (v.1%5,v.2%5)
  have hp : 0 < t := period_pos (by decide) v
  have hd : t ∣ 20 := bound5 v
  by_cases he : t = 20
  · exact Or.inr he
  left
  by_contra hc
  have H : ∀ x y : Fin 5, ¬ (5 ∣ x.val ∧ 5 ∣ y.val) →
      ∀ i : Fin 20, 0 < i.val → i.val ∣ 20 → i.val ≠ 4 →
      ¬ ((Nat.fib (i.val-1)*x.val+Nat.fib i.val*y.val)%5 = x.val ∧
         (Nat.fib i.val*x.val+(Nat.fib (i.val-1)+Nat.fib i.val)*y.val)%5 = y.val) := by
    decide +kernel
  have hmod (x : ℕ) : 5 ∣ x % 5 ↔ 5 ∣ x := by simp [Nat.dvd_iff_mod_eq_zero]
  exact H ⟨_,Nat.mod_lt v.1 (by decide)⟩ ⟨_,Nat.mod_lt v.2 (by decide)⟩
    (by simpa only [hmod] using hv) ⟨t,lt_of_le_of_ne (Nat.le_of_dvd (by decide) hd) he⟩
    hp hd hc ((linear_return hp 5 v.1 v.2).mp dvd_rfl)

lemma return5_test (v : ℕ × ℕ) : minimalPeriod (step 25) (v.1%25,v.2%25) ∣ 20 ↔
    minimalPeriod (step 5) (v.1%5,v.2%5) ∣ 4 := by
  have H : ∀ x y : Fin 25,
    ((Nat.fib 19*x.val + Nat.fib 20*y.val)%25 = x.val ∧
     (Nat.fib 20*x.val+(Nat.fib 19+Nat.fib 20)*y.val)%25 = y.val) ↔
    ((Nat.fib 3*(x.val%5) + Nat.fib 4*(y.val%5))%5 = x.val%5 ∧
     (Nat.fib 4*(x.val%5)+(Nat.fib 3+Nat.fib 4)*(y.val%5))%5 = y.val%5) := by
    decide +kernel
  rw [linear_return (by decide),linear_return (by decide)]
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)] using
    H ⟨_,Nat.mod_lt v.1 (by decide)⟩ ⟨_,Nat.mod_lt v.2 (by decide)⟩

lemma short5 (v : ℕ × ℕ) (hv : ¬ (5 ∣ v.1 ∧ 5 ∣ v.2))
    (hs : minimalPeriod (step 5) (v.1%5,v.2%5) = 4) :
    minimalPeriod (step 25) (v.1%25,v.2%25) = 20 := by
  have hlo := period_mono (by decide : 5 ∣ 25) v
  rw [hs] at hlo
  have hne : ¬ minimalPeriod (step 25) (v.1 % 25,v.2 % 25) ∣ 4 :=
    jump_test (p := 5) (m := 5) (d := 4) (by decide) (by decide) (by decide)
      (by decide +kernel) v hv
  have hhi := (return5_test v).mpr (dvd_of_eq hs)
  obtain ⟨r,hr⟩ := hlo
  rw [hr] at hhi hne ⊢
  have h5 : r ∣ 5 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hhi
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with h|h
  · exact (hne (by rw [h,mul_one])).elim
  · rw [h]

lemma prim5 (v : ℕ × ℕ) (hv : ¬ (5 ∣ v.1 ∧ 5 ∣ v.2)) (r : ℕ) :
    minimalPeriod (step (5*5^r)) (v.1 % (5*5^r),v.2 % (5*5^r)) =
      minimalPeriod (step 5) (v.1%5,v.2%5) * 5^r := by
  rcases base5 v hv with hs|hl
  · rw [hs]
    cases r with
    | zero => simpa using hs
    | succ r =>
      rw [pow_succ', ← mul_assoc, ← mul_assoc]
      exact lift_all (b := 5) (m := 25) (d := 20) (p := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) bound5 v
        (short5 v hv hs)
        (jump_test (by decide) (by decide) (by decide) (by decide +kernel) v hv) r
  · rw [hl]
    have hne : ¬ minimalPeriod (step 25) (v.1%25,v.2%25) ∣ 20 := by
      intro h
      have hl' := (return5_test v).mp h
      rw [hl] at hl'
      exact (by decide : ¬ 20 ∣ 4) hl'
    exact lift_all (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) bound5 v hl hne r

/- The auxiliary modulus m can absorb a few initial factors of p in the
lcm. The threshold L accounts for all of them. -/

lemma prim2 (v : ℕ × ℕ) (hv : ¬ (2 ∣ v.1 ∧ 2 ∣ v.2)) (r : ℕ) :
    minimalPeriod (step (2*2^r)) (v.1 % (2*2^r),v.2 % (2*2^r)) = 3*2^r := by
  cases r with
  | zero => simpa using base2 v hv
  | succ r =>
    rw [pow_succ',← mul_assoc,← mul_assoc]
    exact prim4 v hv r

lemma mixed_step {m p L e d : ℕ} (hm : 0 < m) (hp : p.Prime) (hmp : m.Coprime p)
    (he : ¬ p ∣ e) (hd : d ∣ e * p^L)
    (hb : ∀ v : ℕ × ℕ, minimalPeriod (step m) (v.1 % m,v.2 % m) ∣ d)
    (q : ℕ × ℕ → ℕ)
    (hq : ∀ v : ℕ × ℕ, ¬ (p ∣ v.1 ∧ p ∣ v.2) → ∀ r : ℕ,
      minimalPeriod (step (p*p^r)) (v.1 % (p*p^r),v.2 % (p*p^r)) = q v * p^r)
    (k : ℕ) (hk : L ≤ k) :
    (a (m*p^(k+2)) : ℚ) - a (m*p^(k+1)) =
      p * ((a (m*p^(k+1)) : ℚ) - a (m*p^k)) := by
  have hg (j : ℕ) : p * (m*p^j) = m*p^(j+1) := by rw [pow_succ',mul_left_comm]
  rw [← hg (k+1),← hg k]
  refine diff_recurrence hp.pos (Nat.mul_pos hm (pow_pos hp.pos k)) ?_
  intro v hv
  have hc (j : ℕ) : m.Coprime (p*p^j) := by rw [← pow_succ']; exact hmp.pow_right _
  rw [hg k,hg (k+1),pow_succ' p (k+1),period_coprime (hc (k+1)),
    hq v hv (k+1),pow_succ' p k,period_coprime (hc k),hq v hv k,mul_left_comm (q v) p]
  refine lcm_grows hp he ((hb v).trans (hd.trans (Nat.mul_dvd_mul_left _ ?_)))
  exact dvd_mul_of_dvd_right (pow_dvd_pow p hk) _

lemma family {m p L e d : ℕ} (hm : 0 < m) (hp : p.Prime) (hmp : m.Coprime p)
    (he : ¬ p ∣ e) (hd : d ∣ e * p^L)
    (hb : ∀ v : ℕ × ℕ, minimalPeriod (step m) (v.1 % m,v.2 % m) ∣ d)
    (q : ℕ × ℕ → ℕ)
    (hq : ∀ v : ℕ × ℕ, ¬ (p ∣ v.1 ∧ p ∣ v.2) → ∀ r : ℕ,
      minimalPeriod (step (p*p^r)) (v.1 % (p*p^r),v.2 % (p*p^r)) = q v * p^r)
    (f : ℕ → ℚ) (hf : ∀ k : ℕ, f (k+2) - f (k+1) = p * (f (k+1) - f k))
    (h₀ : (a (m*p^L) : ℚ) = f L) (h₁ : (a (m*p^(L+1)) : ℚ) = f (L+1))
    (n : ℕ) (hn : L ≤ n) : (a (m*p^n) : ℚ) = f n := by
  suffices ∀ k : ℕ, L ≤ k → (a (m*p^k) : ℚ) = f k ∧ (a (m*p^(k+1)) : ℚ) = f (k+1) from
    (this n hn).1
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨h₀,h₁⟩
  | succ k hk ih =>
    refine ⟨ih.2,?_⟩
    have h := mixed_step hm hp hmp he hd hb q hq k hk
    rw [ih.1,ih.2,← hf] at h
    exact sub_left_inj.mp h

/- The initial counts use checked tables for the small factors. Weighting
by a common period D permits all the summation to take place in ℕ. -/

lemma table {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℕ)
    (ht : ∀ x y : Fin m, let d := f x.val y.val
      0 < d ∧
      ((Nat.fib (d-1)*x.val + Nat.fib d*y.val)%m = x.val ∧
       (Nat.fib d*x.val + (Nat.fib (d-1)+Nat.fib d)*y.val)%m = y.val) ∧
      ∀ i : Fin d, 0 < i.val → i.val ∣ d →
      ¬ ((Nat.fib (i.val-1)*x.val+Nat.fib i.val*y.val)%m = x.val ∧
         (Nat.fib i.val*x.val+(Nat.fib (i.val-1)+Nat.fib i.val)*y.val)%m = y.val))
    (x y : ℕ) : minimalPeriod (step m) (x%m,y%m) = f (x%m) (y%m) := by
  obtain ⟨hd,hr,hne⟩ := ht ⟨_,Nat.mod_lt x hm⟩ ⟨_,Nat.mod_lt y hm⟩
  have hr' : minimalPeriod (step m) (x%m,y%m) ∣ f (x%m) (y%m) :=
    (linear_return hd m x y).mpr hr
  refine (Nat.le_of_dvd hd hr').eq_of_not_lt fun h => ?_
  have hp : 0 < minimalPeriod (step m) (x%m,y%m) := period_pos hm (x,y)
  exact hne ⟨_,h⟩ hp hr' ((linear_return hp m x y).mp dvd_rfl)

lemma count_cert {m D k : ℕ} (hm : 0 < m) (hD : 0 < D)
    (hb : ∀ v : ℕ × ℕ, minimalPeriod (step m) (v.1 % m,v.2 % m) ∣ D)
    {f : ℕ → ℕ → ℕ} (ht : ∀ x y, minimalPeriod (step m) (x%m,y%m) = f x y)
    (hs : (∑ x ∈ range m, ∑ y ∈ range m, D / f x y) = D*k) : a m = k := by
  have he (x y : ℕ) : (D : ℚ) * (minimalPeriod (step m) (x%m,y%m) : ℚ)⁻¹ =
      ((D / f x y : ℕ) : ℚ) := by
    rw [← ht,Nat.cast_div (show minimalPeriod (step m) (x%m,y%m) ∣ D from hb (x,y)),div_eq_mul_inv]
    exact Nat.cast_ne_zero.mpr (period_pos hm (x,y)).ne'
  apply Nat.cast_injective (R := ℚ)
  apply mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity)
  rw [a_as_sum hm]
  simp_rw [mul_sum,he,← Nat.cast_sum]
  rw [hs,Nat.cast_mul]

lemma count_two {m n D k : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    (hD : 0 < D) (ha : Nat.fib (D-1) % (m*n) = 1 % (m*n)) (hb : Nat.fib D % (m*n) = 0)
    {f g : ℕ → ℕ → ℕ}
    (hf : ∀ x y, minimalPeriod (step m) (x%m,y%m) = f x y)
    (hg : ∀ x y, minimalPeriod (step n) (x%n,y%n) = g x y)
    (hs : (∑ x ∈ range (m*n), ∑ y ∈ range (m*n), D / Nat.lcm (f x y) (g x y)) = D*k) :
    a (m*n) = k := by
  refine count_cert (Nat.mul_pos hm hn) hD (period_bound hD ha hb)
    (f := fun x y => Nat.lcm (f x y) (g x y)) ?_ hs
  intro x y
  rw [period_coprime h (x,y)]
  exact congrArg₂ Nat.lcm (hf x y) (hg x y)

lemma small1 (x y : ℕ) : minimalPeriod (step 1) (x%1,y%1) =
    (fun _ _ : ℕ => 1) (x%1) (y%1) :=
  table (m := 1) (by decide)
    (fun _ _ => 1) (by decide +kernel) x y

lemma small2 (x y : ℕ) : minimalPeriod (step 2) (x%2,y%2) =
    (fun x y : ℕ => if 2 ∣ x ∧ 2 ∣ y then 1 else 3) (x%2) (y%2) :=
  table (m := 2) (by decide)
    (fun x y => if 2 ∣ x ∧ 2 ∣ y then 1 else 3) (by decide +kernel) x y

lemma small3 (x y : ℕ) : minimalPeriod (step 3) (x%3,y%3) =
    (fun x y : ℕ => if 3 ∣ x ∧ 3 ∣ y then 1 else 8) (x%3) (y%3) :=
  table (m := 3) (by decide)
    (fun x y => if 3 ∣ x ∧ 3 ∣ y then 1 else 8) (by decide +kernel) x y

lemma small4 (x y : ℕ) : minimalPeriod (step 4) (x%4,y%4) =
    (fun x y : ℕ => if 4 ∣ x ∧ 4 ∣ y then 1 else if 2 ∣ x ∧ 2 ∣ y then 3 else 6) (x%4) (y%4) :=
  table (m := 4) (by decide)
    (fun x y => if 4 ∣ x ∧ 4 ∣ y then 1 else if 2 ∣ x ∧ 2 ∣ y then 3 else 6) (by decide +kernel) x y

lemma small5 (x y : ℕ) : minimalPeriod (step 5) (x%5,y%5) =
    (fun x y : ℕ => if 5 ∣ x ∧ 5 ∣ y then 1 else if 5 ∣ x+3*y then 4 else 20) (x%5) (y%5) :=
  table (m := 5) (by decide)
    (fun x y => if 5 ∣ x ∧ 5 ∣ y then 1 else if 5 ∣ x+3*y then 4 else 20) (by decide +kernel) x y

lemma small6 (x y : ℕ) : minimalPeriod (step 6) (x%6,y%6) =
    (fun x y : ℕ => Nat.lcm (if 2 ∣ x ∧ 2 ∣ y then 1 else 3) (if 3 ∣ x ∧ 3 ∣ y then 1 else 8)) (x%6) (y%6) :=
  table (m := 6) (by decide)
    (fun x y => Nat.lcm (if 2 ∣ x ∧ 2 ∣ y then 1 else 3) (if 3 ∣ x ∧ 3 ∣ y then 1 else 8)) (by decide +kernel) x y

lemma small7 (x y : ℕ) : minimalPeriod (step 7) (x%7,y%7) =
    (fun x y : ℕ => if 7 ∣ x ∧ 7 ∣ y then 1 else 16) (x%7) (y%7) :=
  table (m := 7) (by decide)
    (fun x y => if 7 ∣ x ∧ 7 ∣ y then 1 else 16) (by decide +kernel) x y

lemma small8 (x y : ℕ) : minimalPeriod (step 8) (x%8,y%8) =
    (fun x y : ℕ => if 8 ∣ x ∧ 8 ∣ y then 1 else if 4 ∣ x ∧ 4 ∣ y then 3 else if 2 ∣ x ∧ 2 ∣ y then 6 else 12) (x%8) (y%8) :=
  table (m := 8) (by decide)
    (fun x y => if 8 ∣ x ∧ 8 ∣ y then 1 else if 4 ∣ x ∧ 4 ∣ y then 3 else if 2 ∣ x ∧ 2 ∣ y then 6 else 12) (by decide +kernel) x y

lemma small9 (x y : ℕ) : minimalPeriod (step 9) (x%9,y%9) =
    (fun x y : ℕ => if 9 ∣ x ∧ 9 ∣ y then 1 else if 3 ∣ x ∧ 3 ∣ y then 8 else 24) (x%9) (y%9) :=
  table (m := 9) (by decide)
    (fun x y => if 9 ∣ x ∧ 9 ∣ y then 1 else if 3 ∣ x ∧ 3 ∣ y then 8 else 24) (by decide +kernel) x y

lemma small10 (x y : ℕ) : minimalPeriod (step 10) (x%10,y%10) =
    (fun x y : ℕ => Nat.lcm (if 2 ∣ x ∧ 2 ∣ y then 1 else 3) (if 5 ∣ x ∧ 5 ∣ y then 1 else if 5 ∣ x+3*y then 4 else 20)) (x%10) (y%10) :=
  table (m := 10) (by decide)
    (fun x y => Nat.lcm (if 2 ∣ x ∧ 2 ∣ y then 1 else 3) (if 5 ∣ x ∧ 5 ∣ y then 1 else if 5 ∣ x+3*y then 4 else 20)) (by decide +kernel) x y

lemma small16 (x y : ℕ) : minimalPeriod (step 16) (x%16,y%16) =
    (fun x y : ℕ => if 16 ∣ x ∧ 16 ∣ y then 1 else if 8 ∣ x ∧ 8 ∣ y then 3 else if 4 ∣ x ∧ 4 ∣ y then 6 else if 2 ∣ x ∧ 2 ∣ y then 12 else 24) (x%16) (y%16) :=
  table (m := 16) (by decide)
    (fun x y => if 16 ∣ x ∧ 16 ∣ y then 1 else if 8 ∣ x ∧ 8 ∣ y then 3 else if 4 ∣ x ∧ 4 ∣ y then 6 else if 2 ∣ x ∧ 2 ∣ y then 12 else 24) (by decide +kernel) x y

lemma count90 : a 90 = 132 :=
  count_two (m := 10) (n := 9) (D := 120) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small10 small9 (by decide +kernel)

lemma count1 : a 1 = 1 :=
  count_two (m := 1) (n := 1) (D := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small1 small1 (by decide +kernel)

lemma count2 : a 2 = 2 :=
  count_two (m := 1) (n := 2) (D := 3) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small1 small2 (by decide +kernel)

lemma count3 : a 3 = 2 :=
  count_two (m := 1) (n := 3) (D := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small1 small3 (by decide +kernel)

lemma count4 : a 4 = 4 :=
  count_two (m := 1) (n := 4) (D := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small1 small4 (by decide +kernel)

lemma count5 : a 5 = 3 :=
  count_two (m := 1) (n := 5) (D := 20) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small1 small5 (by decide +kernel)

lemma count6 : a 6 = 4 :=
  count_two (m := 2) (n := 3) (D := 24) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small2 small3 (by decide +kernel)

lemma count7 : a 7 = 4 :=
  count_two (m := 1) (n := 7) (D := 16) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small1 small7 (by decide +kernel)

lemma count10 : a 10 = 6 :=
  count_two (m := 2) (n := 5) (D := 60) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small2 small5 (by decide +kernel)

lemma count15 : a 15 = 12 :=
  count_two (m := 3) (n := 5) (D := 40) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small3 small5 (by decide +kernel)

lemma count14 : a 14 = 8 :=
  count_two (m := 2) (n := 7) (D := 48) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small2 small7 (by decide +kernel)

lemma count20 : a 20 = 16 :=
  count_two (m := 4) (n := 5) (D := 60) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small4 small5 (by decide +kernel)

lemma count24 : a 24 = 30 :=
  count_two (m := 3) (n := 8) (D := 24) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small3 small8 (by decide +kernel)

lemma count30 : a 30 = 24 :=
  count_two (m := 6) (n := 5) (D := 120) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small6 small5 (by decide +kernel)

lemma count48 : a 48 = 102 :=
  count_two (m := 3) (n := 16) (D := 24) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small3 small16 (by decide +kernel)

lemma count18 : a 18 = 16 :=
  count_two (m := 2) (n := 9) (D := 24) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) small2 small9 (by decide +kernel)

lemma bound1 (v : ℕ × ℕ) :
    minimalPeriod (step 1) (v.1 % 1,v.2 % 1) ∣ 1 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma bound6 (v : ℕ × ℕ) :
    minimalPeriod (step 6) (v.1 % 6,v.2 % 6) ∣ 24 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

lemma bound10 (v : ℕ × ℕ) :
    minimalPeriod (step 10) (v.1 % 10,v.2 % 10) ∣ 60 :=
  period_bound (by decide) (by decide +kernel) (by decide +kernel) v

theorem bartell_2023 : Bartell2023 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    exact family (m := 3) (p := 2) (L := 3) (e := 1) (d := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound3
      (fun _ => 3) prim2 (fun n => 3 * (3 * 2 ^ n - 14))
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count24]) (by norm_num [count48]) n hn
  · intro n
    simpa only [one_mul] using family (m := 1) (p := 3) (L := 0) (e := 1) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound1
      (fun _ => 8) prim3 (fun n => (3 ^ n + 1) / 2)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count1]) (by norm_num [count3]) n (Nat.zero_le n)
  · intro n hn
    exact family (m := 2) (p := 3) (L := 1) (e := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound2
      (fun _ => 8) prim3 (fun n => 2 * (3 ^ n - 1))
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count6]) (by norm_num [count18]) n hn
  · intro n
    exact family (m := 5) (p := 3) (L := 0) (e := 20) (d := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound5
      (fun _ => 8) prim3 (fun n => (3 ^ (n + 2) - 3) / 2)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count5]) (by norm_num [count15]) n (Nat.zero_le n)
  · intro n hn
    exact family (m := 10) (p := 3) (L := 1) (e := 20) (d := 60)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound10
      (fun _ => 8) prim3 (fun n => 6 * (3 ^ (n + 1) - 5))
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count30]) (by norm_num [count90]) n hn
  · intro n
    simpa only [one_mul] using family (m := 1) (p := 5) (L := 0) (e := 1) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound1
      (fun v => minimalPeriod (step 5) (v.1%5,v.2%5)) prim5 (fun n => (5 ^ n + 1) / 2)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count1]) (by norm_num [count5]) n (Nat.zero_le n)
  · intro n
    exact family (m := 2) (p := 5) (L := 0) (e := 3) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound2
      (fun v => minimalPeriod (step 5) (v.1%5,v.2%5)) prim5 (fun n => 5 ^ n + 1)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count2]) (by norm_num [count10]) n (Nat.zero_le n)
  · intro n
    exact family (m := 3) (p := 5) (L := 0) (e := 8) (d := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound3
      (fun v => minimalPeriod (step 5) (v.1%5,v.2%5)) prim5 (fun n => (5 ^ (n + 1) - 1) / 2)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count3]) (by norm_num [count15]) n (Nat.zero_le n)
  · intro n
    exact family (m := 4) (p := 5) (L := 0) (e := 6) (d := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound4
      (fun v => minimalPeriod (step 5) (v.1%5,v.2%5)) prim5 (fun n => 3 * 5 ^ n + 1)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count4]) (by norm_num [count20]) n (Nat.zero_le n)
  · intro n
    exact family (m := 6) (p := 5) (L := 0) (e := 24) (d := 24)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound6
      (fun v => minimalPeriod (step 5) (v.1%5,v.2%5)) prim5 (fun n => 5 ^ (n + 1) - 1)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count6]) (by norm_num [count30]) n (Nat.zero_le n)
  · intro n
    simpa only [one_mul] using family (m := 1) (p := 7) (L := 0) (e := 1) (d := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound1
      (fun _ => 16) prim7 (fun n => (7 ^ n + 1) / 2)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count1]) (by norm_num [count7]) n (Nat.zero_le n)
  · intro n
    exact family (m := 2) (p := 7) (L := 0) (e := 3) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) bound2
      (fun _ => 16) prim7 (fun n => 7 ^ n + 1)
      (by intro k; simp only [pow_succ]; push_cast; ring)
      (by norm_num [count2]) (by norm_num [count14]) n (Nat.zero_le n)

/- Relate the least positive Fibonacci return to the period of (0,1).
Compute determinants and squares in the residue ring. -/

lemma ring_return (m k : ℕ) (v : ℕ × ℕ) :
    minimalPeriod (step m) (v.1 % m,v.2 % m) ∣ k ↔
    let b := (Nat.fib k : ZMod m)
    let c := (Nat.fib (k+1) : ZMod m)
    (c-b)*v.1 + b*v.2 = v.1 ∧ b*v.1 + c*v.2 = v.2 := by
  rw [return_iff, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  rcases v with ⟨x,y⟩
  cases k with
  | zero => simp
  | succ k =>
    rw [T_coeff, Nat.fib_add_two]
    simp only [Nat.cast_add,Nat.cast_mul,add_sub_cancel_right]

lemma pisano_dvd (m k : ℕ) :
    minimalPeriod (step m) (0,1%m) ∣ k ↔
    Nat.fib k % m = 0 ∧ Nat.fib (k+1) % m = 1 % m := by
  have h := ring_return m k (0,1)
  simp only [Nat.zero_mod, Nat.cast_zero, Nat.cast_one,mul_zero,zero_add,mul_one] at h
  rw [h, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, ← Nat.cast_one (R := ZMod m),
    ZMod.natCast_eq_natCast_iff']

lemma pisano_eq {m : ℕ} (hm : 0 < m) :
    pisano m = minimalPeriod (step m) (0,1%m) := by
  let t := minimalPeriod (step m) (0,1%m)
  let S := {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k+1) % m = 1%m}
  have ht : t ∈ S := ⟨by simpa only [Nat.zero_mod] using period_pos hm (0,1),
    (pisano_dvd m t).mp dvd_rfl⟩
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨t,ht⟩
  exact le_antisymm (Nat.sInf_le ht) (Nat.le_of_dvd hs.1 ((pisano_dvd m _).mpr hs.2))

lemma pisano_pos {m : ℕ} (hm : 0 < m) : 0 < pisano m := by
  rw [pisano_eq hm]
  simpa only [Nat.zero_mod] using period_pos hm (0,1)

lemma pisano_ring {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pisano m ∣ k ↔ (Nat.fib k : ZMod m) = 0 ∧ (Nat.fib (k+1) : ZMod m) = 1 := by
  rw [pisano_eq hm]
  simpa only [Nat.zero_mod,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,zero_add] using
    ring_return m k (0,1)

lemma period_dvd_pisano {m : ℕ} (hm : 0 < m) (v : ℕ × ℕ) :
    minimalPeriod (step m) (v.1%m,v.2%m) ∣ pisano m := by
  obtain ⟨h₁,h₂⟩ := (pisano_ring hm (pisano m)).mp dvd_rfl
  rw [ring_return]
  simp [h₁,h₂]

lemma cassini_ring (m k : ℕ) :
    (Nat.fib (k+1) : ZMod m)^2 - (Nat.fib k : ZMod m) * Nat.fib (k+1) -
      (Nat.fib k : ZMod m)^2 = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ (-1 : ZMod m) k, ← ih]
    ring

lemma fib_twice_ring (m k : ℕ) :
    (Nat.fib (2*k) : ZMod m) = (Nat.fib k : ZMod m)*(2*Nat.fib (k+1) - Nat.fib k) ∧
    (Nat.fib (2*k+1) : ZMod m) = (Nat.fib (k+1) : ZMod m)^2+(Nat.fib k : ZMod m)^2 := by
  have he := (Nat.fib_le_fib_succ (n := k)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  rw [Nat.fib_two_mul,Nat.fib_two_mul_add_one]
  push_cast [Nat.cast_sub he]
  exact ⟨rfl,rfl⟩

/- An even iterate has determinant one. If it fixes a primitive vector,
the fixed-point equations imply trace two. Multiplying them out gives
5 b x = 5 b y = 0, where b is the off-diagonal entry. -/

lemma even_fixed_algebra {R : Type} [CommRing R] (b c x y : R)
    (h5 : IsUnit (5 : R)) (hu : IsUnit x ∨ IsUnit y)
    (he : c^2-b*c-b^2 = 1)
    (hx : (c-b)*x+b*y = x) (hy : b*x+c*y = y) :
    b = 0 ∧ c = 1 := by
  have cancel (a : R) (ha : a*x = 0) (hb : a*y = 0) : a = 0 := by
    rcases hu with h|h
    · exact h.mul_right_cancel (by rw [ha,zero_mul])
    · exact h.mul_right_cancel (by rw [hb,zero_mul])
  have ht : 2*c-b-2 = 0 := by
    apply cancel
    · linear_combination x * he - (c-1) * hx + b * hy
    · linear_combination y * he - (c-b-1) * hy + b * hx
  have hb : 5*b = 0 := by
    apply cancel
    · linear_combination -2 * hx + 4 * hy + (x-2*y) * ht
    · linear_combination 4 * hx + 2 * hy - (2*x+y) * ht
  have h : b = 0 := h5.mul_left_cancel (by rw [hb,mul_zero])
  subst b
  simp only [zero_mul,sub_zero,zero_add,add_zero] at hx hy
  exact ⟨rfl,sub_eq_zero.mp (cancel (c-1) (by rw [sub_mul,hx,one_mul,sub_self])
    (by rw [sub_mul,hy,one_mul,sub_self]))⟩

lemma unit_in_power {p k x : ℕ} (hp : p.Prime) (hk : 0 < k) (hx : ¬ p ∣ x) :
    IsUnit (x : ZMod (p^k)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hx

lemma primitive_even {p k t : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hk : 0 < k)
    (v : ℕ × ℕ) (hv : ¬ (p ∣ v.1 ∧ p ∣ v.2)) (he : Even t)
    (ht : minimalPeriod (step (p^k)) (v.1 % (p^k),v.2 % (p^k)) ∣ t) :
    pisano (p^k) ∣ t := by
  rw [pisano_ring (pow_pos hp.pos k)]
  have hc := cassini_ring (p^k) t
  rw [he.neg_one_pow] at hc
  obtain ⟨hx,hy⟩ := (ring_return _ _ v).mp ht
  have h5' : ¬ p ∣ 5 := fun h =>
    ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).elim hp.ne_one h5
  refine even_fixed_algebra _ _ _ _ ?_ ?_ hc hx hy
  · simpa using unit_in_power hp hk h5'
  · by_cases h : p ∣ v.1
    · exact Or.inr (unit_in_power hp hk (fun h' => hv ⟨h,h'⟩))
    · exact Or.inl (unit_in_power hp hk h)

lemma two_unit {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hk : 0 < k) :
    IsUnit (2 : ZMod (p^k)) := by
  have h2' : ¬ p ∣ 2 := fun h =>
    ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).elim hp.ne_one h2
  simpa using unit_in_power hp hk h2'

lemma pisano_even {m : ℕ} (hm : 2 < m) : Even (pisano m) := by
  obtain ⟨hb,hc⟩ := (pisano_ring (by omega : 0 < m) (pisano m)).mp dvd_rfl
  rcases Nat.even_or_odd (pisano m) with h|h
  · exact h
  have hdet := cassini_ring m (pisano m)
  rw [hb,hc,h.neg_one_pow] at hdet
  have ht : ((2 : ℕ) : ZMod m) = 0 := by
    push_cast
    linear_combination hdet
  exact (hm.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp ht))).elim

/- Write the Pisano period as 2r. For odd primes the one-zero criterion
in A053032 is exactly oddness of r. -/

lemma half_equations {m r : ℕ} (hm : 0 < m) (hr : pisano m = 2*r) :
    let b := (Nat.fib r : ZMod m)
    let c := (Nat.fib (r+1) : ZMod m)
    b*(2*c-b) = 0 ∧ c^2+b^2 = 1 := by
  have hh := (pisano_ring hm (2*r)).mp (dvd_of_eq hr)
  rw [(fib_twice_ring m r).1,(fib_twice_ring m r).2] at hh
  exact hh

lemma even_half {m r : ℕ} (hm : 0 < m) (hu : IsUnit (2 : ZMod m))
    (hr : pisano m = 2*r) (he : Even r) : m ∣ Nat.fib r := by
  obtain ⟨hb,hc⟩ := half_equations hm hr
  have hd := cassini_ring m r
  rw [he.neg_one_pow] at hd
  rw [← ZMod.natCast_eq_zero_iff]
  apply hu.mul_left_cancel
  rw [mul_zero]
  linear_combination (Nat.fib (r+1) : ZMod m) * hb -
    (Nat.fib r : ZMod m) * hc - (Nat.fib r : ZMod m) * hd

lemma odd_half {m r : ℕ} (hm : 0 < m) (hu : IsUnit (2 : ZMod m))
    (hr : pisano m = 2*r) (ho : Odd r) :
    let b := (Nat.fib r : ZMod m)
    let c := (Nat.fib (r+1) : ZMod m)
    b = 2*c ∧ IsUnit b := by
  obtain ⟨hb,hc⟩ := half_equations hm hr
  have hd := cassini_ring m r
  rw [ho.neg_one_pow] at hd
  let b := (Nat.fib r : ZMod m)
  let c := (Nat.fib (r+1) : ZMod m)
  have h : b = 2*c := by
    change b*(2*c-b) = 0 at hb
    change c^2+b^2 = 1 at hc
    change c^2-b*c-b^2 = -1 at hd
    linear_combination (c-b) * hc - c * hd - b * hb
  refine ⟨h,?_⟩
  have h' : c * (5*c) = 1 := by
    change c^2+b^2 = 1 at hc
    rw [h] at hc
    linear_combination hc
  change IsUnit b
  rw [h]
  exact hu.mul ⟨⟨c,5*c,h',(mul_comm _ _).trans h'⟩,rfl⟩

lemma scalar_four {m k : ℕ} (hm : 0 < m) (hz : m ∣ Nat.fib k) : pisano m ∣ 4*k := by
  have hb := (ZMod.natCast_eq_zero_iff _ _).mpr hz
  have hd := cassini_ring m k
  simp only [hb,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at hd
  rw [show 4*k = 2*(2*k) by ring, pisano_ring hm, (fib_twice_ring m (2*k)).1,
    (fib_twice_ring m (2*k)).2,(fib_twice_ring m k).1,(fib_twice_ring m k).2,hb]
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,hd,← pow_mul]
  rw [mul_comm, pow_mul]
  norm_num

lemma in_sequence_iff {p r : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hr : pisano p = 2*r) :
    InA053032 p ↔ Odd r := by
  have hu : IsUnit (2 : ZMod p) := by
    have t := two_unit hp h2 (by decide : 0 < 1)
    rw [pow_one] at t
    exact t
  have hr0 : 0 < r := by have := pisano_pos hp.pos; omega
  let S := (range (pisano p)).filter (fun j => p ∣ Nat.fib j)
  have h0 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (pisano_pos hp.pos),by simp⟩
  constructor
  · rintro ⟨_,_,hs⟩
    rcases Nat.even_or_odd r with he|ho
    · have hmem : r ∈ S := mem_filter.mpr
        ⟨mem_range.mpr (by omega),even_half hp.pos hu hr he⟩
      exact (hr0.ne' (card_le_one.mp (show S.card ≤ 1 from hs.le) r hmem 0 h0)).elim
    · exact ho
  · intro ho
    refine ⟨hp,hp.odd_of_ne_two h2,?_⟩
    have hn : ¬ p ∣ Nat.fib r := by
      intro h
      have : Fact p.Prime := ⟨hp⟩
      exact (odd_half hp.pos hu hr ho).2.ne_zero ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    have hsub : S = {0} := by
      ext k
      rw [mem_singleton]
      refine ⟨?_,fun h => h.symm ▸ h0⟩
      intro h
      obtain ⟨hlt,hz⟩ := mem_filter.mp h
      have hk := mem_range.mp hlt
      have hd := scalar_four hp.pos hz
      rw [hr,show 4*k = 2*(2*k) by ring] at hd
      have hc : Nat.Coprime r 2 := Nat.coprime_two_right.mpr ho
      have hd' := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide) hd)
      rcases Nat.eq_zero_or_pos k with h|h
      · exact h
      have heq : k = r := by
        have hl := Nat.le_of_dvd h hd'
        by_contra hne
        have hl' : 0 < k-r := by omega
        have hd'' := Nat.le_of_dvd hl' (Nat.dvd_sub hd' (dvd_refl r))
        omega
      exact (hn (heq ▸ hz)).elim
    change S.card = 1
    rw [hsub,card_singleton]

/- The period of a primitive vector can only be r or 2r. For odd r a
single line gives all the vectors fixed at time r. -/

lemma half_line {m r : ℕ} (hm : 0 < m) (hu : IsUnit (2 : ZMod m))
    (hr : pisano m = 2*r) (ho : Odd r) :
    ∃ z : ℕ, ∀ x y : ℕ, minimalPeriod (step m) (x%m,y%m) ∣ r ↔ y%m = z*x%m := by
  have : NeZero m := ⟨hm.ne'⟩
  let b := (Nat.fib r : ZMod m)
  let c := (Nat.fib (r+1) : ZMod m)
  obtain ⟨ht,hb⟩ := odd_half hm hu hr ho
  have hc : c^2+b^2 = 1 := (half_equations hm hr).2
  let u := b⁻¹*(1+c)
  have hbu : b*u = 1+c := by
    unfold u
    rw [← mul_assoc,ZMod.mul_inv_of_unit b hb,one_mul]
  refine ⟨u.val,?_⟩
  intro x y
  rw [ring_return _ _ (x,y), ← ZMod.natCast_eq_natCast_iff',Nat.cast_mul,ZMod.natCast_zmod_val]
  change (c-b)*x+b*y = x ∧ b*x+c*y = y ↔ (y : ZMod m) = u*x
  change b = 2*c at ht
  constructor
  · rintro ⟨h,_⟩
    apply hb.mul_left_cancel
    rw [← mul_assoc,hbu]
    linear_combination h + (x : ZMod m) * ht
  · intro h
    have he : b*y = (1+c)*x := by rw [h,← mul_assoc,hbu]
    constructor
    · linear_combination he - (x : ZMod m) * ht
    · apply hb.mul_left_cancel
      linear_combination (x : ZMod m) * hc + (c-1) * he

lemma half_only {p k r : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hk : 0 < k)
    (hr : pisano (p^k) = 2*r)
    (v : ℕ × ℕ) (hv : ¬ (p ∣ v.1 ∧ p ∣ v.2)) :
    minimalPeriod (step (p^k)) (v.1 % (p^k),v.2 % (p^k)) = r ∨
    minimalPeriod (step (p^k)) (v.1 % (p^k),v.2 % (p^k)) = 2*r := by
  let t := minimalPeriod (step (p^k)) (v.1 % (p^k),v.2 % (p^k))
  have hrr := pisano_pos (pow_pos hp.pos k)
  have hrp : 0 < r := by omega
  have ht : t ∣ 2*r := hr ▸ period_dvd_pisano (pow_pos hp.pos k) v
  have hh := primitive_even hp h5 hk v hv (even_two_mul t) (dvd_mul_left t 2)
  rw [hr] at hh
  obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh
  change t = r ∨ t = 2*r
  rw [hu, mul_comm 2] at ht ⊢
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp
      (Nat.dvd_of_mul_dvd_mul_left hrp ht) with h|h
  · exact Or.inl (by rw [h,mul_one])
  · exact Or.inr (by rw [h])

lemma weight_half {p k r : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hk : 0 < k)
    (hr : pisano (p^k) = 2*r)
    (v : ℕ × ℕ) (hv : ¬ (p ∣ v.1 ∧ p ∣ v.2)) :
    (minimalPeriod (step (p^k)) (v.1 % (p^k),v.2 % (p^k)) : ℚ)⁻¹ =
      (pisano (p^k) : ℚ)⁻¹ +
      if minimalPeriod (step (p^k)) (v.1 % (p^k),v.2 % (p^k)) ∣ r then
        (pisano (p^k) : ℚ)⁻¹ else 0 := by
  have hrp := pisano_pos (pow_pos hp.pos k)
  have hr0 : 0 < r := by omega
  rw [hr]
  rcases half_only hp h5 hk hr v hv with h|h
  · rw [h,if_pos dvd_rfl,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  · have hn : ¬ 2*r ∣ r := fun e => by have := Nat.le_of_dvd hr0 e; omega
    rw [h,if_neg hn,add_zero]

/- Count primitive pairs and the extra weight of primitive points on
the fixed line. The latter are indexed by x with p not dividing x. -/

lemma prim_const {p : ℕ} (hp : 0 < p) (n : ℕ) (c : ℚ) :
    (∑ x ∈ range (p*n), ∑ y ∈ range (p*n),
      if p ∣ x ∧ p ∣ y then 0 else c) = (((p:ℚ)*n)^2 - (n:ℚ)^2)*c := by
  have hu : (∑ y ∈ range (p*n), if p ∣ y then c else 0) = (n:ℚ)*c := by
    rw [sum_multiples hp n (fun _ => c), sum_const, nsmul_eq_mul,card_range]
  have he (x : ℕ) : (∑ y ∈ range (p*n), if p ∣ x ∧ p ∣ y then 0 else c) =
      ((p:ℚ)*n)*c - (if p ∣ x then (n:ℚ)*c else 0) := by
    by_cases hx : p ∣ x
    · simp only [hx, true_and, if_true]
      have hconst : ((p:ℚ)*n)*c = ∑ _i ∈ range (p*n), c := by simp
      rw [← hu, hconst, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by split <;> simp
    · simp [hx]
  simp_rw [he]
  rw [sum_sub_distrib, sum_multiples hp n (fun _ => (n:ℚ)*c)]
  simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul]
  ring

lemma prim_line {p : ℕ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) (z : ℕ) (c : ℚ) :
    (∑ x ∈ range (p*n), ∑ y ∈ range (p*n),
      if p ∣ x ∧ p ∣ y then 0 else if y%(p*n) = z*x%(p*n) then c else 0) =
      ((p:ℚ)*n - n)*c := by
  have he (x : ℕ) : (∑ y ∈ range (p*n),
      if p ∣ x ∧ p ∣ y then 0 else if y%(p*n) = z*x%(p*n) then c else 0) =
      c - (if p ∣ x then c else 0) := by
    have hlt := Nat.mod_lt (z*x) (Nat.mul_pos hp hn)
    rw [sum_eq_single_of_mem (z*x%(p*n)) (mem_range.mpr hlt),Nat.mod_mod]
    · by_cases hx : p ∣ x
      · have hy : p ∣ z*x%(p*n) := by
          rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (dvd_mul_right p n),
            ← Nat.dvd_iff_mod_eq_zero]
          exact dvd_mul_of_dvd_right hx _
        simp [hx,hy]
      · simp [hx]
    · intro y hy hne
      rw [Nat.mod_eq_of_lt (mem_range.mp hy),if_neg hne]
      simp
  simp_rw [he]
  rw [sum_sub_distrib, sum_multiples hp n (fun _ => c)]
  simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul]
  ring

lemma half_bonus {p k r : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hr : pisano (p^(k+1)) = 2*r) (c : ℚ) :
    (∑ x ∈ range (p^(k+1)), ∑ y ∈ range (p^(k+1)),
      if p ∣ x ∧ p ∣ y then 0 else
        if minimalPeriod (step (p^(k+1))) (x%(p^(k+1)),y%(p^(k+1))) ∣ r then c else 0) =
    (if Odd r then (p:ℚ)^(k+1)-(p:ℚ)^k else 0)*c := by
  have hm := pow_pos hp.pos (k+1)
  rcases Nat.even_or_odd r with he|ho
  · rw [if_neg (Nat.not_odd_iff_even.mpr he),zero_mul]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    split
    · rfl
    next hv =>
      rw [if_neg]
      intro h
      have hd := primitive_even hp h5 (Nat.succ_pos k) (x,y) hv he h
      have hh := pisano_pos hm
      rw [hr] at hd
      have hl := Nat.le_of_dvd (by omega : 0 < r) hd
      omega
  · rw [if_pos ho]
    obtain ⟨z,hz⟩ := half_line hm (two_unit hp h2 (Nat.succ_pos k)) hr ho
    simp_rw [hz]
    rw [pow_succ' p k,pow_succ' (p:ℚ) k,prim_line hp.pos (pow_pos hp.pos k)]
    push_cast
    rfl

/- The general difference formula does not require a lifting hypothesis.
The nondivisibility at the first Pisano return supplies the lift. -/

lemma prime_difference {p k r : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hr : pisano (p^(k+1)) = 2*r) :
    (a (p^(k+1)) : ℚ) - a (p^k) =
      (((p:ℚ)^(k+1))^2 - ((p:ℚ)^k)^2 +
        (if Odd r then (p:ℚ)^(k+1)-(p:ℚ)^k else 0)) * (pisano (p^(k+1)) : ℚ)⁻¹ := by
  let c := (pisano (p^(k+1)) : ℚ)⁻¹
  have ha := primitive_sum hp.pos (pow_pos hp.pos k)
  have hc := prim_const hp.pos (p^k) c
  rw [← pow_succ'] at ha
  rw [← pow_succ', Nat.cast_pow, ← pow_succ'] at hc
  rw [ha,add_mul, ← hc, ← half_bonus hp h2 h5 hr, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hv : p ∣ x ∧ p ∣ y
  · simp only [if_pos hv,add_zero]
  · simp only [if_neg hv]
    exact weight_half hp h5 (Nat.succ_pos k) hr (x,y) hv

lemma pisano_lift {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : ¬ p^2 ∣ Nat.fib (pisano p)) (k : ℕ) :
    pisano (p^(k+1)) = pisano p * p^k := by
  have hd : 2 ≤ pisano p := by
    have := pisano_pos hp.pos
    obtain ⟨a,ha⟩ := pisano_even hp2
    omega
  have hz : ¬ minimalPeriod (step (p*p)) (0%(p*p),1%(p*p)) ∣ pisano p := by
    rw [Nat.zero_mod,pisano_dvd]
    intro h
    apply hn
    rw [sq,Nat.dvd_iff_mod_eq_zero]
    exact h.1
  have h := lift_all (m := p) (p := p) (b := p) hp hp.pos (dvd_refl _)
    (Nat.mul_dvd_mul (hp.dvd_choose_self (by decide) hp2) (dvd_refl _))
    hd (period_dvd_pisano hp.pos) (0,1) (by simpa only [Nat.zero_mod] using (pisano_eq hp.pos).symm)
    hz k
  rw [pisano_eq (pow_pos hp.pos _),pow_succ']
  simpa only [Nat.zero_mod] using h

lemma prime_step {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h5 : p ≠ 5)
    (hn : ¬ p^2 ∣ Nat.fib (pisano p)) (k : ℕ) [Decidable (InA053032 p)] :
    (a (p^(k+1)) : ℚ) - a (p^k) =
      (((p:ℚ)^(k+1))^2 - ((p:ℚ)^k)^2 +
        (if InA053032 p then (p:ℚ)^(k+1)-(p:ℚ)^k else 0)) * (pisano (p^(k+1)) : ℚ)⁻¹ := by
  obtain ⟨r,hr⟩ := even_iff_exists_two_mul.mp (pisano_even hp2)
  have hd : pisano (p^(k+1)) = 2*(r*p^k) := by rw [pisano_lift hp hp2 hn,hr,mul_assoc]
  have ho : Odd (r*p^k) ↔ InA053032 p := by
    rw [in_sequence_iff hp hp2.ne' hr, Nat.odd_mul]
    exact and_iff_left ((hp.odd_of_ne_two hp2.ne').pow)
  rw [prime_difference hp hp2.ne' h5 hd, if_congr ho rfl rfl]

lemma prime_count {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h5 : p ≠ 5)
    (hn : ¬ p^2 ∣ Nat.fib (pisano p)) [Decidable (InA053032 p)] (n : ℕ) :
    (a (p^n) : ℚ) =
      1 + ((p+1)*((p:ℚ)^n-1) + (if InA053032 p then n*(p-1 : ℚ) else 0)) / pisano p := by
  have hD : 0 < (pisano p : ℚ) := by exact_mod_cast pisano_pos hp.pos
  induction n with
  | zero => simp [count1]
  | succ n ih =>
    have h := prime_step hp hp2 h5 hn n
    rw [pisano_lift hp hp2 hn,ih] at h
    rw [sub_eq_iff_eq_add.mp h]
    have hpos : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    push_cast
    rw [pow_succ]
    split <;> field_simp <;> ring

lemma two_count (n : ℕ) : (a (2^n) : ℚ) = 2^n := by
  simpa only [one_mul] using family (m := 1) (p := 2) (L := 0) (e := 1) (d := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) bound1
    (fun _ => 3) prim2 (fun n => 2^n)
    (by intro k; simp only [pow_succ]; push_cast; ring)
    (by norm_num [count1]) (by norm_num [count2]) n (Nat.zero_le n)

lemma five_excluded : ¬ InA053032 5 := by
  have hd : pisano 5 = 2*10 := by
    rw [pisano_eq (by decide)]
    simpa using small5 0 1
  rw [in_sequence_iff (by decide) (by decide) hd]
  decide

lemma pisano_check {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (hb : Nat.fib d % p = 0)
    (hc : Nat.fib (d+1) % p = 1%p)
    (ht : ∀ i : Fin d, 0 < i.val → i.val ∣ d →
      ¬ (Nat.fib i.val % p = 0 ∧ Nat.fib (i.val+1) % p = 1%p)) : pisano p = d := by
  have hr : pisano p ∣ d := by
    rw [pisano_eq hp,pisano_dvd]
    exact ⟨hb,hc⟩
  refine (Nat.le_of_dvd hd hr).eq_of_not_lt fun h => ?_
  apply ht ⟨_,h⟩ (pisano_pos hp) hr
  exact (pisano_dvd p (pisano p)).mp (dvd_of_eq (pisano_eq hp).symm)

lemma two_general (n : ℕ) :
    (a (2^n) : ℚ) = 1 + (((2:ℚ)+1)*(2^n-1)) / pisano 2 := by
  have h : pisano 2 = 3 := pisano_check (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  rw [h,two_count]
  push_cast
  ring

/- In the quadratic algebra with u² = u + 1, Frobenius applied to
u + (1-u) gives the trace at p. Cassini restricts the two possible
Fibonacci pairs modulo p. -/

lemma fib_root {R : Type} [CommRing R] (u : R) (hu : u^2 = u+1) (n : ℕ) :
    u^n = (Nat.fib (n+1) : R) - Nat.fib n + Nat.fib n * u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.fib_add_two,Nat.cast_add]
    linear_combination (Nat.fib n : R) * hu

lemma fib_trace_prime {p : ℕ} (hp : p.Prime) :
    2*(Nat.fib (p+1) : ZMod p) - Nat.fib p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let K := QuadraticAlgebra (ZMod p) 1 1
  let u : K := QuadraticAlgebra.omega
  have hinj : Injective (algebraMap (ZMod p) K) := (algebraMap (ZMod p) K).injective
  have : CharP K p := charP_of_injective_algebraMap hinj p
  have hu : u^2 = u+1 := by
    unfold u
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_add]
    simp [add_comm]
  have hv : (1-u)^2 = 1-u+1 := by linear_combination hu
  have h : u^p + (1-u)^p = 1 := by
    rw [← add_pow_char, add_sub_cancel,one_pow]
  rw [fib_root u hu, fib_root _ hv] at h
  apply hinj
  simp only [map_sub,map_mul,map_ofNat,map_natCast,map_one]
  linear_combination h

lemma fib_prime_cases {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h5 : p ≠ 5) :
    ((Nat.fib p : ZMod p) = 1 ∧ (Nat.fib (p+1) : ZMod p) = 1) ∨
    ((Nat.fib p : ZMod p) = -1 ∧ (Nat.fib (p+1) : ZMod p) = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let b := (Nat.fib p : ZMod p)
  let c := (Nat.fib (p+1) : ZMod p)
  have ht : 2*c-b = 1 := fib_trace_prime hp
  have hd : c^2-b*c-b^2 = -1 := by
    simpa only [(hp.odd_of_ne_two hp2.ne').neg_one_pow] using cassini_ring p p
  have hu (n : ℕ) (h : n.Prime) (hne : p ≠ n) : IsUnit (n : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr (fun he => ((Nat.dvd_prime h).mp he).elim hp.ne_one hne)).symm)
  have h2u : IsUnit (2 : ZMod p) := by simpa using hu 2 (by decide) hp2.ne'
  have h5u : IsUnit (5 : ZMod p) := by simpa using hu 5 (by decide) h5
  have he : b^2 = 1 := by
    apply h5u.mul_left_cancel
    linear_combination (2*c-b+1) * ht - 4 * hd
  change (b = 1 ∧ c = 1) ∨ (b = -1 ∧ c = 0)
  rcases sq_eq_one_iff.mp he with h|h
  · left
    refine ⟨h,h2u.mul_left_cancel ?_⟩
    linear_combination ht + h
  · right
    refine ⟨h,h2u.mul_left_cancel ?_⟩
    linear_combination ht + h

/- If the prime-square obstruction occurs at the Pisano period, it must
occur at p-1 or p+1. In the second case the extra factor from doubling
is a unit modulo p. -/

lemma regular_of_neighbours {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h5 : p ≠ 5)
    (hm : ¬ p^2 ∣ Nat.fib (p-1)) (ha : ¬ p^2 ∣ Nat.fib (p+1)) :
    ¬ p^2 ∣ Nat.fib (pisano p) := by
  intro hw
  rcases fib_prime_cases hp hp2 h5 with ⟨hb,hc⟩ | ⟨hb,hc⟩
  · have hd : pisano p ∣ p-1 := by
      rw [pisano_ring hp.pos, Nat.sub_add_cancel hp.pos]
      rw [Nat.fib_add_one hp.ne_zero,Nat.cast_add,hb] at hc
      exact ⟨add_right_cancel (hc.trans (zero_add _).symm),hb⟩
    exact hm (hw.trans (Nat.fib_dvd _ _ hd))
  · have hd : (Nat.fib (p+1+1) : ZMod p) = -1 := by
      rw [Nat.fib_add_two,Nat.cast_add,hb,hc,add_zero]
    have ht : pisano p ∣ 2*(p+1) := by
      rw [pisano_ring hp.pos, (fib_twice_ring p (p+1)).1,(fib_twice_ring p (p+1)).2,hd,hc]
      norm_num
    have hz : p^2 ∣ Nat.fib (2*(p+1)) := hw.trans (Nat.fib_dvd _ _ ht)
    rw [Nat.fib_two_mul] at hz
    have hu : ¬ p ∣ 2*Nat.fib (p+1+1) - Nat.fib (p+1) := by
      intro e
      have he := (ZMod.natCast_eq_zero_iff _ _).mpr e
      have hl := (Nat.fib_le_fib_succ (n := p+1)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      rw [Nat.cast_sub hl,Nat.cast_mul,hd,hc] at he
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by linear_combination -he
      exact hp2.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h2))
    exact ha (((hp.coprime_iff_not_dvd.mpr hu).pow_left 2).dvd_of_dvd_mul_right hz)

lemma early_neighbours (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (h5 : p ≠ 5)
    (hlt : p < 100) : ¬ p^2 ∣ Nat.fib (p-1) ∧ ¬ p^2 ∣ Nat.fib (p+1) := by
  have h : ∀ i : Fin 100, i.val.Prime → 2 < i.val → i.val ≠ 5 →
      ¬ i.val^2 ∣ Nat.fib (i.val-1) ∧ ¬ i.val^2 ∣ Nat.fib (i.val+1) := by decide +kernel
  exact h ⟨p,hlt⟩ hp hp2 h5

/- Use the finite check for all eligible primes below 100 to discharge
the individual prime formulas, independently of the two hypotheses. -/

lemma small_count {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h5 : p ≠ 5)
    (hlt : p < 100) [Decidable (InA053032 p)] (n : ℕ) :
    (a (p^n) : ℚ) =
      1 + ((p+1)*((p:ℚ)^n-1) + (if InA053032 p then n*(p-1 : ℚ) else 0)) / pisano p := by
  obtain ⟨hm,ha⟩ := early_neighbours p hp hp2 h5 hlt
  exact prime_count hp hp2 h5 (regular_of_neighbours hp hp2 h5 hm ha) n

lemma prime_11 (n : ℕ) : (a (11^n) : ℚ) = (6 * 11 ^ n - 1) / 5 + n := by
  classical
  have hd : pisano 11 = 10 := pisano_check (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : InA053032 11 := by
    rw [in_sequence_iff (r := 5) (by decide) (by decide) hd]
    decide
  rw [small_count (p := 11) (by decide) (by decide) (by decide) (by decide),
    if_pos hs,hd]
  push_cast
  ring

lemma prime_13 (n : ℕ) : (a (13^n) : ℚ) = (13 ^ n + 1) / 2 := by
  classical
  have hd : pisano 13 = 28 := pisano_check (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : ¬ InA053032 13 := by
    rw [in_sequence_iff (r := 14) (by decide) (by decide) hd]
    decide
  rw [small_count (p := 13) (by decide) (by decide) (by decide) (by decide),
    if_neg hs,hd]
  push_cast
  ring

lemma prime_17 (n : ℕ) : (a (17^n) : ℚ) = (17 ^ n + 1) / 2 := by
  classical
  have hd : pisano 17 = 36 := pisano_check (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : ¬ InA053032 17 := by
    rw [in_sequence_iff (r := 18) (by decide) (by decide) hd]
    decide
  rw [small_count (p := 17) (by decide) (by decide) (by decide) (by decide),
    if_neg hs,hd]
  push_cast
  ring

lemma prime_19 (n : ℕ) : (a (19^n) : ℚ) = (10 * 19 ^ n - 1) / 9 + n := by
  classical
  have hd : pisano 19 = 18 := pisano_check (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : InA053032 19 := by
    rw [in_sequence_iff (r := 9) (by decide) (by decide) hd]
    decide
  rw [small_count (p := 19) (by decide) (by decide) (by decide) (by decide),
    if_pos hs,hd]
  push_cast
  ring

lemma prime_23 (n : ℕ) : (a (23^n) : ℚ) = (23 ^ n + 1) / 2 := by
  classical
  have hd : pisano 23 = 48 := pisano_check (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : ¬ InA053032 23 := by
    rw [in_sequence_iff (r := 24) (by decide) (by decide) hd]
    decide
  rw [small_count (p := 23) (by decide) (by decide) (by decide) (by decide),
    if_neg hs,hd]
  push_cast
  ring

lemma prime_29 (n : ℕ) : (a (29^n) : ℚ) = (15 * 29 ^ n - 8) / 7 + 2 * n := by
  classical
  have hd : pisano 29 = 14 := pisano_check (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hs : InA053032 29 := by
    rw [in_sequence_iff (r := 7) (by decide) (by decide) hd]
    decide
  rw [small_count (p := 29) (by decide) (by decide) (by decide) (by decide),
    if_pos hs,hd]
  push_cast
  ring

/-- The minus case of the prime-square obstruction. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 100 ≤ p → ¬ p^2 ∣ Nat.fib (p-1)

/-- The plus case of the prime-square obstruction. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 100 ≤ p → ¬ p^2 ∣ Nat.fib (p+1)

lemma all_odd_count (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h5 : p ≠ 5) [Decidable (InA053032 p)] (n : ℕ) :
    (a (p^n) : ℚ) =
      1 + ((p+1)*((p:ℚ)^n-1) + (if InA053032 p then n*(p-1 : ℚ) else 0)) / pisano p := by
  rcases lt_or_ge p 100 with h|h
  · exact small_count hp hp2 h5 h n
  · exact prime_count hp hp2 h5
      (regular_of_neighbours hp hp2 h5 (h₁ p hp h) (h₂ p hp h)) n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a015134_c2.main := by
  classical
  intro h₁ h₂
  refine ⟨bartell_2023,prime_11,prime_13,prime_17,prime_19,prime_23,prime_29,?_,?_⟩
  · intro p n hp hs h5
    rcases hp.two_le.eq_or_lt with h|h
    · subst p
      simpa only [Nat.cast_ofNat] using two_general n
    · rw [all_odd_count h₁ h₂ hp h h5, if_neg hs,add_zero]
  · intro p n hs
    have h5 : p ≠ 5 := fun h => five_excluded (h ▸ hs)
    have hp2 : 2 < p := lt_of_le_of_ne hs.1.two_le (by
      rintro rfl
      exact (by decide : ¬ Odd 2) hs.2.1)
    rw [all_odd_count h₁ h₂ hs.1 hp2 h5,if_pos hs]

end OMA.R_oeis_a015134_c2_R1
