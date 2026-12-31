import OMAReductions.R_finance_calibrated_lsv_wellposed_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @Pampasgras (statement), @MonMothma1ABY (reduction)
-- Credit: @MonMothma1ABY
/-!
# Uniqueness in law for the calibrated Heston-type local stochastic volatility model

Source: https://arxiv.org/abs/2504.14343
(C. Reisinger, M. Tsianni, Section 1, equation (3).) The site fixes the regularity of the data, the notion of
weak solution and the restriction to uniqueness in law; `main` follows the text of the site.
Credit: @Pampasgras

We use a whole-line explicit difference scheme. The mesh can depend on the
number of differences being estimated. A single ultrafilter tending to zero
then works for every order. Quadratic remainder estimates pass to this
limit even at the two time faces.
-/

noncomputable section
open Classical Filter Set
open scoped Topology ContDiff
open OMA.S_finance_calibrated_lsv_wellposed
namespace OMA.LsvGrid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (h : ℝ) : (ℤ → E) →ₗ[ℝ] (ℤ → E) where
  toFun f i := h⁻¹ • (f (i+1) - f i)
  map_add' f g := by ext i; simp only [Pi.add_apply]; module
  map_smul' a f := by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; module

def J (h : ℝ) : ℕ → (ℤ → E) →ₗ[ℝ] (ℤ → E)
  | 0 => LinearMap.id
  | n+1 => (J h n).comp (D h)

theorem dz (h : ℝ) (f : ℤ → E) (i : ℤ) :
    D h f i = h⁻¹ • (f (i+1) - f i) := rfl

@[simp] theorem jz (h : ℝ) (f : ℤ → E) : J h 0 f = f := rfl

theorem js (h : ℝ) (k : ℕ) (f : ℤ → E) :
    J h (k+1) f = J h k (D h f) := rfl

theorem dj (h : ℝ) (k : ℕ) (f : ℤ → E) :
    D h (J h k f) = J h (k+1) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (D h f)

def shift (m : ℤ) (f : ℤ → E) (i : ℤ) := f (i+m)

theorem jshift (h : ℝ) (m : ℤ) (k : ℕ) (f : ℤ → E) :
    J h k (shift m f) = shift m (J h k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have e : D h (shift m f) = shift m (D h f) := by
      funext i
      simp only [dz, shift, add_right_comm i 1 m]
    rw [js, e, ih, js]

theorem inc {h : ℝ} (hh : 0 < h) (f : ℤ → E) (i : ℤ) :
    f (i+1) - f i = h • D h f i := by
  rw [dz, smul_inv_smul₀ hh.ne']

def Bd (h : ℝ) (k : ℕ) (M : ℝ) (f : ℤ → E) :=
  ∀ j ≤ k, ∀ i, ‖J h j f i‖ ≤ M

variable {h M C : ℝ} {k : ℕ} {f : ℤ → E} {c : ℤ → ℝ}

theorem Bd.low (hf : Bd h (k+1) M f) : Bd h k M f :=
  fun j hj => hf j (hj.trans (Nat.le_succ k))

theorem Bd.diff (hf : Bd h (k+1) M f) : Bd h k M (D h f) :=
  fun j hj => hf (j+1) (Nat.succ_le_succ hj)

theorem Bd.sh (hf : Bd h k M f) (m : ℤ) : Bd h k M (shift m f) := by
  intro j hj i
  rw [jshift]
  exact hf j hj _

theorem Bd.sub {g : ℤ → E} {N : ℝ} (hf : Bd h k M f) (hg : Bd h k N g) :
    Bd h k (M+N) (f-g) := by
  intro j hj i
  rw [map_sub, Pi.sub_apply]
  exact (norm_sub_le ..).trans (add_le_add (hf j hj i) (hg j hj i))

theorem prodD (h : ℝ) (c : ℤ → ℝ) (f : ℤ → E) :
    D h (c • f) = c • D h f + D h c • shift 1 f := by
  funext i
  simp only [dz, Pi.smul_apply', Pi.add_apply, shift, smul_eq_mul]
  module

theorem prodJ (h : ℝ) (k : ℕ) (c : ℤ → ℝ) (f : ℤ → E) :
    J h (k+1) (c • f) = J h k (c • D h f) + J h k (D h c • shift 1 f) := by
  rw [js, prodD, map_add]

theorem product (hc : Bd h k C c) (hf : Bd h k M f) (i : ℤ) :
    ‖J h k (c • f) i‖ ≤ 2^k * C * M := by
  induction k generalizing c f with
  | zero =>
    rw [jz, Pi.smul_apply', norm_smul, pow_zero, one_mul]
    exact mul_le_mul (hc 0 le_rfl i) (hf 0 le_rfl i) (norm_nonneg _)
      ((norm_nonneg _).trans (hc 0 le_rfl i))
  | succ k ih =>
    rw [prodJ, Pi.add_apply]
    exact (norm_add_le ..).trans ((add_le_add (ih hc.low hf.diff)
      (ih hc.diff (hf.low.sh 1))).trans (by rw [pow_succ]; exact le_of_eq (by ring)))

theorem Bd.prod (hc : Bd h k C c) (hf : Bd h k M f) :
    Bd h k (2^k * C * M) (c • f) := by
  have hC := (norm_nonneg _).trans (hc 0 (Nat.zero_le _) 0)
  have hM := (norm_nonneg _).trans (hf 0 (Nat.zero_le _) 0)
  intro j hj i
  have a : Bd h j C c := fun l hl => hc l (hl.trans hj)
  have b : Bd h j M f := fun l hl => hf l (hl.trans hj)
  have p : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj
  exact (product a b i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right p hC) hM)

/-- Moving the leading transport term past k differences costs no derivatives. -/
theorem transport (hc : Bd h k C c) (hf : Bd h k M f) (i : ℤ) :
    ‖J h k (c • D h f) i - c i • D h (J h k f) i‖ ≤ 2^k * C * M := by
  induction k generalizing f c with
  | zero =>
    simp only [jz, Pi.smul_apply', sub_self, norm_zero, pow_zero, one_mul]
    exact mul_nonneg ((norm_nonneg _).trans (hc 0 le_rfl i))
      ((norm_nonneg _).trans (hf 0 le_rfl i))
  | succ k ih =>
    rw [prodJ, Pi.add_apply, js h k f, add_sub_right_comm]
    exact (norm_add_le ..).trans ((add_le_add (ih hc.low hf.diff)
      (product hc.diff (hf.diff.sh 1) i)).trans (by rw [pow_succ]; exact le_of_eq (by ring)))

def lap (h : ℝ) (f : ℤ → E) := shift (-1) (D h (D h f))
def op (h : ℝ) (c : ℤ → ℝ) (f : ℤ → E) := c • (lap h f - D h f)

theorem lapD (h : ℝ) (f : ℤ → E) : D h (lap h f) = lap h (D h f) :=
  jshift h (-1) 1 (D h (D h f))

theorem diffusion (hc : Bd h k C c) (hf : Bd h k M f) (i : ℤ) :
    ‖J h k (c • lap h f) i - (c i • lap h (J h k f) i +
      ((k : ℝ) * D h c i) • D h (J h k f) i)‖ ≤ 2^k * C * M := by
  induction k generalizing f with
  | zero =>
    simp only [jz, Pi.smul_apply', Nat.cast_zero, zero_mul, zero_smul, add_zero,
      sub_self, norm_zero, pow_zero, one_mul]
    exact mul_nonneg ((norm_nonneg _).trans (hc 0 le_rfl i))
      ((norm_nonneg _).trans (hf 0 le_rfl i))
  | succ k ih =>
    have eq : shift 1 (lap h f) = D h (D h f) := by
      funext j
      simp [lap, shift]
    rw [prodJ, lapD, eq, Pi.add_apply, js h k f, Nat.cast_succ]
    have a := ih hc.low hf.diff
    have b := transport hc.diff hf.diff i
    refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le ..).trans
      ((add_le_add a b).trans (by rw [pow_succ]; exact le_of_eq (by ring))))
    module

theorem commutator (hc : Bd h k C c) (hf : Bd h k M f) (i : ℤ) :
    ‖J h k (op h c f) i - (c i • lap h (J h k f) i +
      ((k : ℝ) * D h c i - c i) • D h (J h k f) i)‖ ≤ 2^(k+1) * C * M := by
  rw [op, smul_sub, map_sub, Pi.sub_apply]
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le ..).trans
    ((add_le_add (diffusion hc hf i) (transport hc hf i)).trans
      (by rw [pow_succ]; exact le_of_eq (by ring))))
  module

/-- A time step h³ makes both signs of a bounded transport harmless
once h is small compared to the ellipticity constant. -/
def dt (h : ℝ) := h^3

theorem average {a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (hb : |b| * h ≤ a) (hs : 3 * h * a ≤ 1)
    (hf : ∀ i, ‖f i‖ ≤ M) (i : ℤ) :
    ‖f i + dt h • (a • lap h f i + b • D h f i)‖ ≤ M := by
  let l := h*a
  let r := h*(a+b*h)
  have lo := (abs_le.mp (show |b*h| ≤ a by rwa [abs_mul, abs_of_pos hh])).1
  have hi := (abs_le.mp (show |b*h| ≤ a by rwa [abs_mul, abs_of_pos hh])).2
  have hl : 0 ≤ l := mul_nonneg hh.le ha
  have hr : 0 ≤ r := mul_nonneg hh.le (by linarith)
  have hm : 0 ≤ 1-l-r := by
    dsimp [l,r]
    linarith [mul_le_mul_of_nonneg_left hi hh.le]
  have e : f i + dt h • (a • lap h f i + b • D h f i) =
      l • f (i-1) + r • f (i+1) + (1-l-r) • f i := by
    have e₁ : dt h • a • lap h f i =
        (h*a) • ((f (i+1)-f i) - (f i-f (i-1))) := by
      have e₀ : i + -1 = i-1 := (sub_eq_add_neg i 1).symm
      simp only [lap, shift, dz, e₀, sub_add_cancel]
      rw [← smul_sub, smul_smul, smul_smul, smul_smul]
      congr 1
      unfold dt
      field_simp <;> ring
    have e₂ : dt h • b • D h f i = (h*(b*h)) • (f (i+1)-f i) := by
      rw [dz, smul_smul, smul_smul]
      congr 1
      unfold dt
      field_simp <;> ring
    rw [smul_add, e₁, e₂]
    dsimp [l,r]
    module
  rw [e]
  have aux (d : ℝ) (hd : 0 ≤ d) (j : ℤ) : ‖d • f j‖ ≤ d*M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hf j) hd
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (aux _ hl _) (aux _ hr _))) (aux _ hm _)).trans (le_of_eq (by ring)))

def step (h : ℝ) (c : ℤ → ℝ) (f : ℤ → E) := f + dt h • op h c f

theorem stable {a : ℝ} (hh : 0 < h) (ha : 0 < a) (hC : 0 ≤ C)
    (floorC : ∀ i, a ≤ c i) (hc : Bd h (k+1) C c)
    (small : ((k : ℝ)*C+C)*h ≤ a) (size : 3*h*C ≤ 1)
    (hf : Bd h k M f) : Bd h k ((1 + dt h * (2^(k+1)*C))*M) (step h c f) := by
  have hM := (norm_nonneg _).trans (hf 0 (Nat.zero_le _) 0)
  have hd : 0 ≤ dt h := by unfold dt; positivity
  intro j hj i
  have hc' : Bd h j C c := fun n hn => hc.low n (hn.trans hj)
  have hf' : Bd h j M f := fun n hn => hf n (hn.trans hj)
  have ca : |c i| ≤ C := by simpa using hc 0 (Nat.zero_le _) i
  have da : |D h c i| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hc.diff 0 (Nat.zero_le _) i
  have cb := (abs_le.mp ca).2
  let b := (j : ℝ)*D h c i - c i
  have hb : |b| * h ≤ c i := by
    have p : |b| ≤ (k : ℝ)*C+C := by
      refine (abs_sub ..).trans (add_le_add ?_ ca)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (Nat.cast_le.mpr hj) da (abs_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right p hh.le).trans (small.trans (floorC i))
  have avg := average hh (ha.le.trans (floorC i)) hb
    ((mul_le_mul_of_nonneg_left cb (by positivity)).trans size) (hf j hj) i
  let A := c i • lap h (J h j f) i + b • D h (J h j f) i
  have err : ‖dt h • (J h j (op h c f) i - A)‖ ≤ dt h * (2^(k+1)*C*M) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    have p : (2:ℝ)^(j+1) ≤ 2^(k+1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj)
    exact mul_le_mul_of_nonneg_left ((commutator hc' hf' i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p hC) hM)) hd
  rw [step, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le ..).trans
    ((add_le_add avg err).trans (le_of_eq (by ring))))
  dsimp [A, b]
  module

/-! Sampling smooth functions on the spatial lattice. -/

def sample (h : ℝ) (g : ℝ → E) (i : ℤ) := g (i*h)

def slide (h : ℝ) (g : ℝ → E) (x : ℝ) (i : ℤ) := g (x+i*h)

theorem slide_deriv {g g' : ℝ → E} (hg : ∀ x, HasDerivAt g (g' x) x)
    (h : ℝ) (k : ℕ) (x : ℝ) (i : ℤ) :
    HasDerivAt (fun y => J h k (slide h g y) i) (J h k (slide h g' x) i) x := by
  induction k generalizing i with
  | zero =>
    simpa [slide, Function.comp_def] using
      (hg (x+i*h)).scomp x ((hasDerivAt_id' x).add_const ((i : ℝ)*h))
  | succ k ih =>
    simp only [← dj, dz]
    exact ((ih (i+1)).sub (ih i)).const_smul _

theorem slide_bound (hh : 0 < h) (g : ℕ → ℝ → E)
    (hg : ∀ j x, HasDerivAt (g j) (g (j+1) x) x)
    (hk : ∀ x, ‖g k x‖ ≤ M) (x : ℝ) (i : ℤ) :
    ‖J h k (slide h (g 0) x) i‖ ≤ M := by
  induction k generalizing g x i with
  | zero => exact hk _
  | succ k ih =>
    let F := fun y => J h k (slide h (g 0) y) i
    have der := fun y => slide_deriv (hg 0) h k y i
    have lip : ‖F (x+h) - F x‖ ≤ M * ‖x+h-x‖ := by
      apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => (der y).differentiableAt) _ (mem_univ _) (mem_univ _)
      intro y _
      rw [(der y).deriv]
      exact ih (fun n => g (n+1)) (fun j => hg (j+1)) hk y i
    have e : slide h (g 0) (x+h) = shift 1 (slide h (g 0) x) := by
      funext j
      simp only [slide, shift, Int.cast_add, Int.cast_one]
      congr 1
      ring
    dsimp only [F] at lip
    rw [e, jshift, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] at lip
    rw [← dj, dz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh),
      inv_mul_le_iff₀ hh, mul_comm h]
    exact lip

theorem sample_bound (hh : 0 < h) (g : ℕ → ℝ → E)
    (hg : ∀ j x, HasDerivAt (g j) (g (j+1) x) x)
    (hk : ∀ x, ‖g k x‖ ≤ M) (i : ℤ) :
    ‖J h k (sample h (g 0)) i‖ ≤ M := by
  have eq : slide h (g 0) 0 = sample h (g 0) := by funext j; simp [slide, sample]
  simpa only [eq] using slide_bound hh g hg hk 0 i

theorem collectBd {ι : Type} (P : ι → Prop) (H : ι → ℝ) (F : ι → ℤ → E)
    (w : ι → ℝ) (hw : ∀ i, P i → 0 ≤ w i)
    (u : ∀ j, ∃ A : ℝ, ∀ i, P i → ∀ m, ‖J (H i) j (F i) m‖ ≤ A*w i)
    (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, P i → Bd (H i) k (A*w i) (F i) := by
  choose B hB using u
  let A := ∑ j ∈ Finset.range (k+1), |B j|
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro i hi j hj m
  refine (hB j i hi m).trans (mul_le_mul_of_nonneg_right ?_ (hw i hi))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

abbrev strip (T : ℝ) := Icc 0 T ×ˢ (univ : Set ℝ)
abbrev Pt := ℝ × ℝ
variable {T a b t : ℝ} {σ : Pt → ℝ}

def ex : Pt := (0,1)

def ev (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Pt) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f (fun _ => ex)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
        intro f
        have e : ‖ex‖ = 1 := by norm_num [ex, Prod.norm_def, max_def]
        simpa [e] using! f.le_opNorm (fun _ => ex))

theorem ev_le (n : ℕ) (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => Pt) ℝ) :
    ‖ev n f‖ ≤ ‖f‖ := by
  have e : ‖ex‖ = 1 := by norm_num [ex, Prod.norm_def, max_def]
  simpa [e] using! f.le_opNorm (fun _ => ex)

def jet (T : ℝ) (σ : Pt → ℝ) (r : ℝ) (n : ℕ) (x : ℝ) :=
  ev n (iteratedFDerivWithin ℝ n σ (strip T) (r,x))

theorem jet_zero (T : ℝ) (σ : Pt → ℝ) (r x : ℝ) :
    jet T σ r 0 x = σ (r,x) := by
  rfl

theorem jet_diff (hT : 0 < T) (hs : IsLocalVol T a b σ) (n : ℕ) :
    DifferentiableOn ℝ (iteratedFDerivWithin ℝ n σ (strip T)) (strip T) :=
  hs.smooth.differentiableOn_iteratedFDerivWithin
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)

theorem jet_deriv (hT : 0 < T) (hs : IsLocalVol T a b σ) {r : ℝ} (hr : r ∈ Icc 0 T)
    (n : ℕ) (x : ℝ) : HasDerivAt (jet T σ r n) (jet T σ r (n+1) x) x := by
  have line : HasDerivAt (fun y : ℝ => (r,y)) ex x :=
    (hasDerivAt_const x r).prodMk (hasDerivAt_id' x)
  have d := (jet_diff hT hs n (r,x) ⟨hr, trivial⟩).hasFDerivWithinAt
  have m : ∀ᶠ y : ℝ in 𝓝 x, (r,y) ∈ strip T := Eventually.of_forall fun _ => ⟨hr, trivial⟩
  have z := d.comp_hasDerivAt x line m
  exact (ev n).hasFDerivAt.comp_hasDerivAt x z

theorem jet_lip (hT : 0 < T) (hs : IsLocalVol T a b σ) (n : ℕ) :
    ∃ B : ℝ, ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖jet T σ r n x - jet T σ s n x‖ ≤ B * |r-s| := by
  obtain ⟨B,hB⟩ := hs.bounded (n+1)
  refine ⟨B, fun r hr s ht x => ?_⟩
  have cv : Convex ℝ (strip T) := (convex_Icc _ _).prod convex_univ
  have d := cv.norm_image_sub_le_of_norm_fderivWithin_le (jet_diff hT hs n)
    (C := B) (fun z hz => by rw [norm_fderivWithin_iteratedFDerivWithin]; exact hB z hz)
    (show (s,x) ∈ strip T from ⟨ht,trivial⟩) (show (r,x) ∈ strip T from ⟨hr,trivial⟩)
  rw [jet, jet, ← map_sub]
  apply (ev_le ..).trans
  simpa [Prod.norm_def, Real.norm_eq_abs] using d

def vol (σ : Pt → ℝ) (h r : ℝ) := sample h (fun x => σ (r,x))
def coef (σ : Pt → ℝ) (h r : ℝ) :=
  (2 : ℝ)⁻¹ • (vol σ h r • vol σ h r)

theorem coef_val (σ : Pt → ℝ) (h r : ℝ) (i : ℤ) :
    coef σ h r i = σ (r,i*h)^2/2 := by
  simp only [coef, vol, sample, Pi.smul_apply, Pi.smul_apply', smul_eq_mul, Pi.mul_apply]
  ring

theorem vol_bd (hT : 0 < T) (hs : IsLocalVol T a b σ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → ∀ r ∈ Icc 0 T, Bd h k A (vol σ h r) := by
  let P := fun z : Pt => 0 < z.1 ∧ z.2 ∈ Icc 0 T
  suffices ∃ A : ℝ, 0 ≤ A ∧ ∀ i : Pt, P i →
      Bd i.1 k (A*1) (vol σ i.1 i.2) by
    obtain ⟨A,hA,u⟩ := this
    exact ⟨A,hA,fun h hh r hr => by simpa using u (h,r) ⟨hh,hr⟩⟩
  apply collectBd P Prod.fst (fun z => vol σ z.1 z.2) (fun _ => 1)
    (fun _ _ => zero_le_one) _ k
  intro j
  obtain ⟨B,hB⟩ := hs.bounded j
  refine ⟨B, ?_⟩
  rintro ⟨h,r⟩ ⟨hh,hr⟩ i
  have d := sample_bound (k := j) (M := B) hh (jet T σ r) (jet_deriv hT hs hr)
    (fun x => (ev_le ..).trans (hB (r,x) ⟨hr,trivial⟩)) i
  have eq : jet T σ r 0 = fun x => σ (r,x) := funext (jet_zero T σ r)
  rw [eq] at d
  simpa only [mul_one, vol] using d

theorem vol_lip (hT : 0 < T) (hs : IsLocalVol T a b σ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      Bd h k (A*|r-s|) (vol σ h r - vol σ h s) := by
  let P := fun z : ℝ × Pt => 0 < z.1 ∧ z.2 ∈ Icc 0 T ×ˢ Icc 0 T
  let F := fun z : ℝ × Pt => vol σ z.1 z.2.1 - vol σ z.1 z.2.2
  let w := fun z : ℝ × Pt => |z.2.1-z.2.2|
  have aux (j : ℕ) : ∃ A : ℝ, ∀ i, P i → ∀ m, ‖J i.1 j (F i) m‖ ≤ A*w i := by
    obtain ⟨B,hB⟩ := jet_lip hT hs j
    refine ⟨B, ?_⟩
    rintro ⟨h,r,s⟩ ⟨hh,hr,ht⟩ i
    let g := fun n x => jet T σ r n x - jet T σ s n x
    have d := sample_bound (k := j) hh g (fun n x =>
      (jet_deriv hT hs hr n x).sub (jet_deriv hT hs ht n x)) (hB r hr s ht) i
    have eq : sample h (g 0) = F (h,r,s) := by
      funext l
      simp [sample, g, F, vol, jet_zero]
    rw [eq] at d
    exact d
  obtain ⟨A,hA,u⟩ := collectBd P Prod.fst F w (fun _ _ => abs_nonneg _) aux k
  exact ⟨A,hA,fun h hh r hr s ht => u (h,r,s) ⟨hh,hr,ht⟩⟩

theorem Bd.half (hf : Bd h k M f) : Bd h k M ((2 : ℝ)⁻¹ • f) := by
  intro j hj i
  rw [map_smul, Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num [Real.norm_eq_abs])).trans (hf j hj i)

theorem coef_bounds (hT : 0 < T) (hs : IsLocalVol T a b σ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ r ∈ Icc 0 T,
      Bd h k C (coef σ h r) ∧ ∀ s ∈ Icc 0 T,
        Bd h k (C*|r-s|) (coef σ h r - coef σ h s) := by
  obtain ⟨A,hA,u⟩ := vol_bd hT hs k
  obtain ⟨B,hB,v⟩ := vol_lip hT hs k
  refine ⟨2^k*A*A + 2^k*B*(A+A), by positivity, ?_⟩
  intro h hh r hr
  constructor
  · intro j hj i
    exact (((u h hh r hr).prod (u h hh r hr)).half j hj i).trans
      (le_add_of_nonneg_right (by positivity))
  intro s ht
  let p := vol σ h r
  let q := vol σ h s
  have eq : coef σ h r - coef σ h s =
      (2 : ℝ)⁻¹ • ((p-q) • p - q • (q-p)) := by
    funext i
    simp only [coef, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply', smul_eq_mul, Pi.mul_apply, p, q]
    ring
  rw [eq]
  have a₁ := (v h hh r hr s ht).prod (u h hh r hr)
  have a₂ := (u h hh s ht).prod (v h hh s ht r hr)
  rw [abs_sub_comm s r] at a₂
  intro j hj i
  apply ((a₁.sub a₂).half j hj i).trans
  nlinarith only [show 0 ≤ 2^k*A*A*|r-s| by positivity]

def mode (q x : ℝ) := Complex.exp ((q : ℂ) * (x : ℂ) * Complex.I)

theorem mode_bd (q : ℝ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → Bd h k A (sample h (mode q)) := by
  let z := (q : ℂ) * Complex.I
  let g := fun j : ℕ => fun x => z^j * mode q x
  have der (j : ℕ) (x : ℝ) : HasDerivAt (g j) (g (j+1) x) x := by
    have e : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have d := (((e.const_mul (q : ℂ)).mul_const Complex.I).cexp).const_mul (z^j)
    exact d.congr_deriv (by dsimp only [g, mode, z]; ring)
  let A := ∑ j ∈ Finset.range (k+1), ‖z‖^j
  refine ⟨A, by unfold A; positivity, ?_⟩
  intro h hh j hj i
  have d := sample_bound (k := j) (M := ‖z‖^j) hh g der (by
    intro x
    have e : ‖mode q x‖ = 1 := by simp [mode, Complex.norm_exp]
    change ‖z^j * mode q x‖ ≤ ‖z‖^j
    rw [norm_mul, norm_pow, e, mul_one]) i
  have eq : g 0 = mode q := by funext x; simp [g]
  rw [eq] at d
  exact d.trans (Finset.single_le_sum (f := fun j => ‖z‖^j)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-! Uniform estimates for the time recursion. -/

structure Data where
  T : ℝ
  a : ℝ
  b : ℝ
  σ : Pt → ℝ
  t : ℝ
  q : ℝ
  hT : 0 < T
  ha : 0 < a
  hs : IsLocalVol T a b σ
  ht : t ∈ Ioc 0 T

abbrev Grid (F : Type) := ℝ → ℤ → ℤ → F

def valid (t h : ℝ) (n : ℤ) := 0 ≤ n ∧ (n : ℝ)*dt h ≤ t

theorem dt_pos (hh : 0 < h) : 0 < dt h := pow_pos hh _

theorem valid.mid {n m j : ℤ} (hn : valid t h n) (hm : valid t h m)
    (hh : 0 < h) (hj : j ∈ uIcc n m) : valid t h j := by
  constructor
  · exact (le_min hn.1 hm.1).trans hj.1
  have H : ((max n m : ℤ) : ℝ)*dt h ≤ t := by
    rcases le_total n m with e|e
    · rw [max_eq_right e]; exact hm.2
    · rw [max_eq_left e]; exact hn.2
  exact (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj.2) (dt_pos hh).le).trans H

def Uniform (t : ℝ) (F : Grid E) :=
  ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n, valid t h n → Bd h k M (F h n)

def Slow (t : ℝ) (F : Grid E) :=
  ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ n, valid t h n → valid t h (n+1) → Bd h k (M*dt h) (F h (n+1) - F h n)

def spatial (h : ℝ) (f : ℤ → E) := lap h f - D h f

theorem Bd.spatial_bd (hf : Bd h (k+2) M f) :
    Bd h k (M+M) (spatial h f) :=
  (hf.diff.diff.sh (-1)).sub hf.diff.low

theorem spatial_sub (h : ℝ) (f g : ℤ → E) :
    spatial h (f-g) = spatial h f - spatial h g := by
  funext i
  simp only [spatial, lap, shift, map_sub, Pi.sub_apply]
  abel

variable (d : Data)

def time (h : ℝ) (n : ℤ) := d.t - n*dt h
def coeff : Grid ℝ := fun h n => coef d.σ h (time d h n)

theorem time_mem (hh : 0 < h) {n : ℤ} (hn : valid d.t h n) :
    time d h n ∈ Icc 0 d.T :=
  ⟨sub_nonneg.mpr hn.2, (sub_le_self _ (mul_nonneg (by exact_mod_cast hn.1 : (0 : ℝ) ≤ (n : ℝ))
    (dt_pos hh).le)).trans d.ht.2⟩

theorem coeff_ge (hh : 0 < h) {n : ℤ} (hn : valid d.t h n) (i : ℤ) :
    d.a^2/2 ≤ coeff d h n i := by
  rw [coeff, coef_val]
  have lb := (d.hs.mem _ (time_mem d hh hn) (i*h)).1
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ d.ha.le lb _) (by norm_num)

theorem coeff_reg : Uniform d.t (coeff d) ∧ Slow d.t (coeff d) := by
  constructor
  · intro k
    obtain ⟨C,hC,u⟩ := coef_bounds d.hT d.hs k
    refine ⟨C,hC,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact fun n hn => (u h hh _ (time_mem d hh hn)).1
  intro k
  obtain ⟨C,hC,u⟩ := coef_bounds d.hT d.hs k
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  intro n hn hm
  have b := (u h hh _ (time_mem d hh hm)).2 _ (time_mem d hh hn)
  rw [show time d h (n+1) - time d h n = -dt h by
    unfold time; push_cast; ring, abs_neg, abs_of_pos (dt_pos hh)] at b
  exact b

def run (h : ℝ) : ℕ → ℤ → ℂ
  | 0 => sample h (mode d.q)
  | n+1 => step h (coeff d h n) (run h n)

def val : Grid ℂ := fun h n => run d h n.toNat
def rate : Grid ℂ := fun h n => op h (coeff d h n) (val d h n)

theorem advance (h : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    val d h (n+1) - val d h n = dt h • rate d h n := by
  have e : (n+1).toNat = n.toNat+1 := by
    rw [← Int.toNat_natCast (n.toNat+1), Int.natCast_succ, Int.toNat_of_nonneg hn]
  change run d h (n+1).toNat - run d h n.toNat = _
  rw [e, run, step, Int.toNat_of_nonneg hn, add_sub_cancel_left] <;> rfl

theorem val_bd : Uniform d.t (val d) := by
  intro k
  obtain ⟨C,hC,hc⟩ := (coeff_reg d).1 (k+1)
  obtain ⟨A,hA,hi⟩ := mode_bd d.q k
  let B := 2^(k+1)*C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.exp (d.t * B) * A, by positivity, ?_⟩
  have lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have small := (lim.const_mul ((k : ℝ)*C+C)).eventually
    (gt_mem_nhds (show ((k : ℝ)*C+C)*0 < d.a^2/2 by
      rw [mul_zero]; have := d.ha; positivity))
  have size := ((lim.const_mul 3).mul_const C).eventually
    (gt_mem_nhds (show 3*(0:ℝ)*C < 1 by simp))
  filter_upwards [self_mem_nhdsWithin, hc, small, size] with h hh hc' hs hz
  have hp := dt_pos hh
  have aux (m : ℕ) (hm : (m : ℝ)*dt h ≤ d.t) :
      Bd h k ((1 + dt h * B)^m * A) (run d h m) := by
    induction m with
    | zero => simpa [run] using hi h hh
    | succ m ih =>
      have hm' : (m : ℝ)*dt h ≤ d.t := by push_cast at hm; linarith
      have ok : valid d.t h m := ⟨by positivity, by simpa using hm'⟩
      rw [run, pow_succ', mul_assoc]
      exact stable hh (by have := d.ha; positivity : 0 < d.a^2/2) hC
        (coeff_ge d hh ok) (hc' m ok) (le_of_lt hs) (le_of_lt hz) (ih hm')
  intro n hn j hj i
  have hn' : (n.toNat : ℝ)*dt h ≤ d.t := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.1]
    exact hn.2
  apply (aux _ hn' j hj i).trans
  apply mul_le_mul_of_nonneg_right _ hA
  calc
    _ ≤ Real.exp (dt h * B)^n.toNat :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn' hB)

theorem rate_bd : Uniform d.t (rate d) := by
  intro k
  obtain ⟨A,hA,u⟩ := val_bd d (k+2)
  obtain ⟨B,hB,v⟩ := (coeff_reg d).1 k
  refine ⟨2^k*B*(A+A), by positivity, ?_⟩
  filter_upwards [u,v] with h hu hv
  exact fun n hn => (hv n hn).prod (hu n hn).spatial_bd

theorem val_slow : Slow d.t (val d) := by
  intro k
  obtain ⟨A,hA,u⟩ := rate_bd d k
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin,u] with h hh hu
  intro n hn _ j hj i
  rw [advance d h hn.1, map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (dt_pos hh), mul_comm A]
  exact mul_le_mul_of_nonneg_left (hu n hn j hj i) (dt_pos hh).le

theorem rate_slow : Slow d.t (rate d) := by
  intro k
  obtain ⟨A,hA,u⟩ := val_bd d (k+2)
  obtain ⟨B,hB,v⟩ := val_slow d (k+2)
  obtain ⟨C,hC,w⟩ := (coeff_reg d).1 k
  obtain ⟨L,hL,y⟩ := (coeff_reg d).2 k
  refine ⟨2^k*L*(A+A) + 2^k*C*(B+B), by positivity, ?_⟩
  filter_upwards [u,v,w,y] with h hu hv hw hy
  intro n hn hm
  have eq : rate d h (n+1) - rate d h n =
      (coeff d h (n+1) - coeff d h n) • spatial h (val d h (n+1)) -
      coeff d h n • spatial h (val d h n - val d h (n+1)) := by
    rw [spatial_sub, sub_smul, smul_sub]
    unfold rate op spatial
    abel
  rw [eq]
  have b : Bd h (k+2) (B*dt h) (val d h n - val d h (n+1)) := by
    intro j hj i
    rw [← neg_sub, map_neg, Pi.neg_apply, norm_neg]
    exact hv n hn hm j hj i
  have est := ((hy n hn hm).prod (hu _ hm).spatial_bd).sub ((hw n hn).prod b.spatial_bd)
  convert est using 1
  ring

/-! Discrete first-order Taylor estimates on rectangles. -/

theorem walk (F : ℤ → E) (n m : ℤ) (B : ℝ)
    (u : ∀ j ∈ uIcc n m, j+1 ∈ uIcc n m → ‖F (j+1) - F j‖ ≤ B) :
    ‖F m - F n‖ ≤ B * |(m : ℝ) - n| := by
  refine Int.inductionOn' (motive := fun l =>
    (∀ j ∈ uIcc n l, j+1 ∈ uIcc n l → ‖F (j+1) - F j‖ ≤ B) →
    ‖F l - F n‖ ≤ B * |(l:ℝ) - n|) m n ?_ ?_ ?_ u
  · simp
  · intro j hj ih edge
    have sj : uIcc n j ⊆ uIcc n (j+1) :=
      uIcc_subset_uIcc_left (mem_uIcc_of_le hj (by simp))
    have v := ih (fun i hi hi' => edge i (sj hi) (sj hi'))
    have w := edge j (sj right_mem_uIcc) right_mem_uIcc
    apply (norm_sub_le_norm_sub_add_norm_sub (F (j+1)) (F j) (F n)).trans
    apply (add_le_add w v).trans
    have p : (n : ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    rw [abs_of_nonneg (sub_nonneg.mpr p), abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)+1-n)]
    exact le_of_eq (by ring)
  · intro j hj ih edge
    have sj : uIcc n j ⊆ uIcc n (j-1) :=
      uIcc_subset_uIcc_left (mem_uIcc_of_ge (by simp) hj)
    have v := ih (fun i hi hi' => edge i (sj hi) (sj hi'))
    have w := edge (j-1) right_mem_uIcc (by rw [sub_add_cancel]; exact sj right_mem_uIcc)
    rw [sub_add_cancel, norm_sub_rev] at w
    apply (norm_sub_le_norm_sub_add_norm_sub (F (j-1)) (F j) (F n)).trans
    apply (add_le_add w v).trans
    have p : (j : ℝ) ≤ n := by exact_mod_cast hj
    push_cast
    rw [abs_of_nonpos (sub_nonpos.mpr p), abs_of_nonpos (by linarith : (j:ℝ)-1-n ≤ 0)]
    exact le_of_eq (by ring)

theorem line_est (F : ℤ → E) (n m : ℤ) (v : E) {s : ℝ} (hs : 0 < s) (B : ℝ)
    (u : ∀ j ∈ uIcc n m, j+1 ∈ uIcc n m → ‖F (j+1) - F j - s • v‖ ≤ B*s) :
    ‖F m - F n - ((m:ℝ)*s-n*s) • v‖ ≤ B * |(m:ℝ)*s-n*s| := by
  let G := fun j : ℤ => F j - ((j:ℝ)*s) • v
  have a : ∀ j ∈ uIcc n m, j+1 ∈ uIcc n m → ‖G (j+1) - G j‖ ≤ B*s := by
    intro j hj hj'
    have eq : G (j+1) - G j = F (j+1) - F j - s • v := by
      unfold G
      push_cast
      module
    rw [eq]
    exact u j hj hj'
  have b := walk G n m _ a
  rw [← sub_mul, abs_mul, abs_of_pos hs, ← mul_assoc, mul_right_comm B]
  refine le_trans (le_of_eq (congrArg norm ?_)) b
  unfold G
  module

def spanG (h : ℝ) (n m i j : ℤ) :=
  |(m:ℝ)*dt h - n*dt h| + |(j:ℝ)*h - i*h|

theorem box_est (F : ℤ → ℤ → E) (n m i j : ℤ) (v w : E) (hh : 0 < h) (B : ℝ)
    (u : ∀ l ∈ uIcc n m, l+1 ∈ uIcc n m →
      ‖F (l+1) i - F l i - dt h • v‖ ≤ B*dt h)
    (z : ∀ l ∈ uIcc i j, l+1 ∈ uIcc i j →
      ‖F m (l+1) - F m l - h • w‖ ≤ B*h) :
    ‖F m j - F n i - (((m:ℝ)*dt h-n*dt h) • v + ((j:ℝ)*h-i*h) • w)‖ ≤
      B * spanG h n m i j := by
  have a := line_est (fun l => F l i) n m v (dt_pos hh) B u
  have b := line_est (F m) i j w hh B z
  rw [spanG, mul_add]
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le ..).trans (add_le_add a b))
  abel

def fld (F : Grid E) (k : ℕ) : Grid E := fun h n => J h k (F h n)

def glip (t h L : ℝ) (G : ℤ → ℤ → E) :=
  ∀ n m i j, valid t h n → valid t h m →
    ‖G m j - G n i‖ ≤ L * spanG h n m i j

theorem grid_lip {F : Grid E} (u : Uniform t F) (v : Slow t F) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), glip t h L (fld F k h) := by
  obtain ⟨A,hA,ha⟩ := u (k+1)
  obtain ⟨B,hB,hb⟩ := v k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hb] with h hh a b
  intro n m i j hn hm
  have hp : 0 < h := hh
  have l : ∀ r ∈ uIcc n m, r+1 ∈ uIcc n m →
      ‖fld F k h (r+1) i - fld F k h r i - dt h • (0:E)‖ ≤ (A+B)*dt h := by
    intro r hr hr'
    have d₁ := b r (hn.mid hm hp hr) (hn.mid hm hp hr') k le_rfl i
    rw [map_sub, Pi.sub_apply] at d₁
    rw [smul_zero, sub_zero]
    exact d₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (dt_pos hp).le)
  have r : ∀ z ∈ uIcc i j, z+1 ∈ uIcc i j →
      ‖fld F k h m (z+1) - fld F k h m z - h • (0:E)‖ ≤ (A+B)*h := by
    intro z _ _
    rw [smul_zero, sub_zero, inc hp, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_comm]
    unfold fld
    rw [dj]
    exact mul_le_mul_of_nonneg_right
      ((a m hm (k+1) le_rfl z).trans (le_add_of_nonneg_right hB)) hp.le
  simpa only [smul_zero, add_zero, sub_zero] using
    box_est (fld F k h) n m i j 0 0 hp (A+B) l r

theorem inner_span {s : ℝ} (hs : 0 < s) {n m l : ℤ} (hl : l ∈ uIcc n m) :
    |(l:ℝ)*s-n*s| ≤ |(m:ℝ)*s-n*s| := by
  have mono : Monotone (fun i : ℤ => (i:ℝ)*s) :=
    fun _ _ e => mul_le_mul_of_nonneg_right (Int.cast_le.mpr e) hs.le
  exact abs_sub_left_of_mem_uIcc (mono.mapsTo_uIcc hl)

def V := fld (val d)
def W := fld (rate d)

theorem taylor_grid (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m i j, valid d.t h n → valid d.t h m →
      ‖V d k h m j - V d k h n i -
        (((m:ℝ)*dt h-n*dt h) • W d k h n i + ((j:ℝ)*h-i*h) • V d (k+1) h n i)‖ ≤
        L * spanG h n m i j * spanG h n m i j := by
  obtain ⟨A,hA,ha⟩ := grid_lip (rate_bd d) (rate_slow d) k
  obtain ⟨B,hB,hb⟩ := grid_lip (val_bd d) (val_slow d) (k+1)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hb] with h hh a b
  intro n m i j hn hm
  have hp : 0 < h := hh
  have sp : 0 ≤ spanG h n m i j := by unfold spanG; positivity
  apply box_est (V d k h) n m i j _ _ hp
  · intro l hl _
    have e : V d k h (l+1) i - V d k h l i = dt h • W d k h l i := by
      unfold V W fld
      rw [← Pi.sub_apply, ← map_sub, advance d h (hn.mid hm hp hl).1,
        map_smul, Pi.smul_apply]
    rw [e, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (dt_pos hp), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (dt_pos hp).le
    apply (a n l i i hn (hn.mid hm hp hl)).trans
    apply mul_le_mul (le_add_of_nonneg_right hB) _ (by unfold spanG; positivity) (by positivity)
    simpa [spanG] using (inner_span (dt_pos hp) hl).trans
      (le_add_of_nonneg_right (abs_nonneg ((j:ℝ)*h-i*h)))
  · intro l hl _
    have e : V d k h m (l+1) - V d k h m l = h • V d (k+1) h m l := by
      unfold V fld
      rw [inc hp, dj]
    rw [e, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply (b n m i l hn hm).trans
    exact mul_le_mul (le_add_of_nonneg_left hA) (add_le_add le_rfl (inner_span hp hl))
      (by unfold spanG; positivity) (by positivity)

/-! Simultaneous limits. Backward time is built into the sampling map. -/

abbrev ultra := Ultrafilter.of (𝓝[>] (0:ℝ))
abbrev mesh : Filter ℝ := ultra

theorem fine : mesh ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
theorem positive : ∀ᶠ h in mesh, 0 < h := fine self_mem_nhdsWithin
theorem shrink : Tendsto (fun h => h) mesh (𝓝 0) :=
  tendsto_id.mono_left (fine.trans nhdsWithin_le_nhds)

def idx (s x : ℝ) : ℤ := ⌊x / s⌋
def row (t h : ℝ) (p : Pt) := idx (dt h) (t-p.1)
def col (h : ℝ) (p : Pt) := idx h p.2

theorem row_ok {p : Pt} (hp : p ∈ strip t) (hh : 0 < h) :
    valid t h (row t h p) :=
  ⟨Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hp.1.2) (dt_pos hh).le),
    (sub_nonneg.mp (Int.sub_floor_div_mul_nonneg (t-p.1) (dt_pos hh))).trans
      (sub_le_self _ hp.1.1)⟩

theorem round_lim {s : ℝ → ℝ} (u : Tendsto s mesh (𝓝 0))
    (v : ∀ᶠ h in mesh, 0 < s h) (x : ℝ) :
    Tendsto (fun h => (idx (s h) x : ℝ)*s h) mesh (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
  filter_upwards [v] with h hh
  rw [idx, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (Int.sub_floor_div_mul_nonneg x hh)]
  exact (Int.sub_floor_div_mul_lt x hh).le

theorem row_lim (t : ℝ) (p : Pt) :
    Tendsto (fun h => (row t h p : ℝ)*dt h) mesh (𝓝 (t-p.1)) :=
  round_lim (s := dt) (by change Tendsto (fun h : ℝ => h ^ 3) mesh (𝓝 0); simpa using shrink.pow 3)
    (positive.mono fun _ hh => dt_pos hh) _

theorem col_lim (p : Pt) :
    Tendsto (fun h => (col h p : ℝ)*h) mesh (𝓝 p.2) := round_lim shrink positive _

def length₁ (p q : Pt) := |p.1-q.1| + |q.2-p.2|

theorem span_lim (t : ℝ) (p q : Pt) :
    Tendsto (fun h => spanG h (row t h p) (row t h q) (col h p) (col h q))
      mesh (𝓝 (length₁ p q)) := by
  have e := ((row_lim t q).sub (row_lim t p)).abs.add ((col_lim q).sub (col_lim p)).abs
  rw [show t-q.1-(t-p.1) = p.1-q.1 by ring] at e
  exact e

theorem length_le (p q : Pt) : length₁ p q ≤ 2 * ‖q-p‖ := by
  rw [length₁, abs_sub_comm p.1, two_mul]
  simpa only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] using
    add_le_add (norm_fst_le (q-p)) (norm_snd_le (q-p))

def readG (t : ℝ) (G : Grid ℂ) (p : Pt) (h : ℝ) := G h (row t h p) (col h p)
def traceG (t : ℝ) (G : Grid ℂ) (p : Pt) := limUnder mesh (readG t G p)

theorem trace_lim {F : Grid ℂ} (u : Uniform t F) (k : ℕ) {p : Pt} (hp : p ∈ strip t) :
    Tendsto (readG t (fld F k) p) mesh (𝓝 (traceG t (fld F k) p)) := by
  obtain ⟨M,_,b⟩ := u k
  let f := readG t (fld F k) p
  have e : ∀ᶠ h in mesh, f h ∈ Metric.closedBall (0:ℂ) M := by
    filter_upwards [positive,b.filter_mono fine] with h hh a
    rw [Metric.mem_closedBall, dist_zero_right]
    exact a _ (row_ok hp hh) k le_rfl _
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds'
    (ultra.map f) (by exact e)
  exact ⟨x,hx⟩

theorem trace_bounded {F : Grid ℂ} (u : Uniform t F) (k : ℕ) :
    ∃ M : ℝ, ∀ p ∈ strip t, ‖traceG t (fld F k) p‖ ≤ M := by
  obtain ⟨M,_,b⟩ := u k
  refine ⟨M, fun p hp => le_of_tendsto (trace_lim u k hp).norm ?_⟩
  filter_upwards [positive,b.filter_mono fine] with h hh a
  exact a _ (row_ok hp hh) k le_rfl _

theorem trace_cont {F : Grid ℂ} (u : Uniform t F) (v : Slow t F) (k : ℕ) :
    ContinuousOn (traceG t (fld F k)) (strip t) := by
  obtain ⟨L,hL,b⟩ := grid_lip u v k
  intro p hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e : Tendsto (fun q : Pt => L * (2*‖q-p‖)) (𝓝[strip t] p) (𝓝 0) := by
    have a : Continuous (fun q : Pt => L * (2*‖q-p‖)) := by fun_prop
    simpa using (a.continuousWithinAt (s := strip t) (x := p)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
  filter_upwards [self_mem_nhdsWithin] with q hq
  apply le_trans _ (mul_le_mul_of_nonneg_left (length_le p q) hL)
  apply le_of_tendsto_of_tendsto
    ((trace_lim u k hq).sub (trace_lim u k hp)).norm ((span_lim t p q).const_mul L)
  filter_upwards [positive,b.filter_mono fine] with h hh a
  exact a _ _ _ _ (row_ok hp hh) (row_ok hq hh)

def U (k : ℕ) := traceG d.t (V d k)
def R (k : ℕ) := traceG d.t (W d k)

theorem ulim (k : ℕ) {p : Pt} (hp : p ∈ strip d.t) :
    Tendsto (readG d.t (V d k) p) mesh (𝓝 (U d k p)) := trace_lim (val_bd d) k hp

theorem rlim (k : ℕ) {p : Pt} (hp : p ∈ strip d.t) :
    Tendsto (readG d.t (W d k) p) mesh (𝓝 (R d k p)) := trace_lim (rate_bd d) k hp

theorem taylor_lim (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ strip d.t, ∀ q ∈ strip d.t,
      ‖U d k q - U d k p - ((p.1-q.1) • R d k p + (q.2-p.2) • U d (k+1) p)‖ ≤
        L * length₁ p q * length₁ p q := by
  obtain ⟨L,hL,b⟩ := taylor_grid d k
  refine ⟨L,hL,fun p hp q hq => ?_⟩
  have tm := (row_lim d.t q).sub (row_lim d.t p)
  rw [show d.t-q.1-(d.t-p.1) = p.1-q.1 by ring] at tm
  have a := ((ulim d k hq).sub (ulim d k hp)).sub
    ((tm.smul (rlim d k hp)).add (((col_lim q).sub (col_lim p)).smul (ulim d (k+1) hp)))
  have s := span_lim d.t p q
  apply le_of_tendsto_of_tendsto a.norm ((s.const_mul L).mul s)
  filter_upwards [positive,b.filter_mono fine] with h hh e
  exact e _ _ _ _ (row_ok hp hh) (row_ok hq hh)

def lin (v w : ℂ) : Pt →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

theorem has_diff (k : ℕ) {p : Pt} (hp : p ∈ strip d.t) :
    HasFDerivWithinAt (U d k) (lin (-R d k p) (U d (k+1) p)) (strip d.t) p := by
  obtain ⟨L,hL,b⟩ := taylor_lim d k
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have e : Tendsto (fun q : Pt => 4*L*‖q-p‖) (𝓝[strip d.t] p) (𝓝 0) := by
    have a : Continuous (fun q : Pt => 4*L*‖q-p‖) := by fun_prop
    simpa using (a.continuousWithinAt (s := strip d.t) (x := p)).tendsto
  filter_upwards [self_mem_nhdsWithin,e.eventually (gt_mem_nhds he)] with q hq hε
  have eq : lin (-R d k p) (U d (k+1) p) (q-p) =
      (p.1-q.1) • R d k p + (q.2-p.2) • U d (k+1) p := by
    change (q.1-p.1) • (-R d k p) + (q.2-p.2) • U d (k+1) p = _
    rw [smul_neg, ← neg_smul, neg_sub]
  rw [eq]
  refine (b p hp q hq).trans ?_
  have hn : 0 ≤ length₁ p q := by unfold length₁; positivity
  calc
    _ ≤ L * (2 * ‖q-p‖) * (2 * ‖q-p‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (length_le p q) hL) (length_le p q)
        hn (by positivity)
    _ = 4 * L * ‖q-p‖ * ‖q-p‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hε) (norm_nonneg _)

/-! Identification of the equation and the classical derivatives. -/

theorem coeff_lim {p : Pt} (hp : p ∈ strip d.t) :
    Tendsto (fun h => coeff d h (row d.t h p) (col h p)) mesh (𝓝 (d.σ p ^ 2 / 2)) := by
  have hp' : p ∈ strip d.T := ⟨⟨hp.1.1,hp.1.2.trans d.ht.2⟩,trivial⟩
  have a := (row_lim d.t p).const_sub d.t
  rw [sub_sub_cancel] at a
  have b : Tendsto (fun h => (time d h (row d.t h p), (col h p:ℝ)*h))
      mesh (𝓝[strip d.T] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨a.prodMk_nhds (col_lim p),
      positive.mono fun _ hh => ⟨time_mem d hh (row_ok hp hh),trivial⟩⟩
  have c := (d.hs.smooth.continuousOn p hp').tendsto.comp b
  simp only [coeff, coef_val]
  exact (c.pow 2).div_const 2

theorem lap_lim {p : Pt} (hp : p ∈ strip d.t) :
    Tendsto (fun h => lap h (val d h (row d.t h p)) (col h p)) mesh (𝓝 (U d 2 p)) := by
  obtain ⟨A,hA,b⟩ := val_bd d 3
  let g := fun h => lap h (val d h (row d.t h p)) (col h p)
  have e : Tendsto (fun h => readG d.t (V d 2) p h - g h) mesh (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun h => h*A) mesh (𝓝 0) by simpa using shrink.mul_const A)
    filter_upwards [positive,b.filter_mono fine] with h hh u
    let i := col h p
    let n := row d.t h p
    let f := D h (D h (val d h n))
    change ‖f i - f (i + -1)‖ ≤ h*A
    have z := inc hh f (i + -1)
    rw [show i + -1 + 1 = i by simp] at z
    rw [z, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (u n (row_ok hp hh) 3 le_rfl _) hh.le
  simpa only [sub_sub_cancel, sub_zero] using (ulim d 2 hp).sub e

theorem equation {p : Pt} (hp : p ∈ strip d.t) :
    R d 0 p = (d.σ p ^ 2 / 2) • (U d 2 p - U d 1 p) :=
  tendsto_nhds_unique (rlim d 0 hp)
    ((coeff_lim d hp).smul ((lap_lim d hp).sub (ulim d 1 hp)))

theorem higher (k : ℕ) {n : WithTop ℕ∞}
    (han : n ≠ ω) (a : ContDiffOn ℝ n (R d k) (strip d.t))
    (b : ContDiffOn ℝ n (U d (k+1)) (strip d.t)) :
    ContDiffOn ℝ (n+1) (U d k) (strip d.t) := by
  have ud : UniqueDiffOn ℝ (strip d.t) := (uniqueDiffOn_Icc d.ht.1).prod uniqueDiffOn_univ
  rw [contDiffOn_succ_iff_fderivWithin ud]
  refine ⟨fun p hp => (has_diff d k hp).differentiableWithinAt,
    fun e => (han e).elim, ?_⟩
  have c : ContDiffOn ℝ n (fun p => lin (-R d k p) (U d (k+1) p)) (strip d.t) :=
    ((contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight a.neg).add
      ((contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight b)
  exact c.congr fun p hp => (has_diff d k hp).fderivWithin (ud p hp)

theorem one (k : ℕ) : ContDiffOn ℝ 1 (U d k) (strip d.t) := by
  simpa using higher d k (n := 0) (by simp)
    (contDiffOn_zero.mpr (trace_cont (rate_bd d) (rate_slow d) k))
    (contDiffOn_zero.mpr (trace_cont (val_bd d) (val_slow d) (k+1)))

theorem two : ContDiffOn ℝ 2 (U d 0) (strip d.t) := by
  have a : ContDiffOn ℝ 1 d.σ (strip d.t) :=
    (d.hs.smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))).mono
      (fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans d.ht.2⟩,trivial⟩)
  have b : ContDiffOn ℝ 1 (fun p => d.σ p ^ 2 / 2) (strip d.t) := by
    simp only [div_eq_mul_inv]
    exact (a.pow 2).mul contDiffOn_const
  have c : ContDiffOn ℝ 1 (R d 0) (strip d.t) :=
    (b.smul ((one d 2).sub (one d 1))).congr (fun _ hp => equation d hp)
  simpa only [one_add_one_eq_two] using higher d 0 (n := 1) (by simp) c (one d 1)

theorem space_eq {r : ℝ} (hr : r ∈ Icc 0 d.t) (k : ℕ) :
    deriv (fun x => U d k (r,x)) = fun x => U d (k+1) (r,x) := by
  funext x
  have line : HasDerivAt (fun y : ℝ => (r,y)) ((0,1) : Pt) x :=
    (hasDerivAt_const x r).prodMk (hasDerivAt_id' x)
  have m : ∀ᶠ y : ℝ in 𝓝 x, (r,y) ∈ strip d.t := Eventually.of_forall fun _ => ⟨hr,trivial⟩
  have z := (has_diff d k (p := (r,x)) ⟨hr,trivial⟩).comp_hasDerivAt x line m
  simpa [Function.comp_def, lin] using z.deriv

theorem time_eq {r : ℝ} (hr : r ∈ Ioo 0 d.t) (x : ℝ) :
    deriv (fun s => U d 0 (s,x)) r = -R d 0 (r,x) := by
  have line : HasDerivAt (fun s : ℝ => (s,x)) ((1,0) : Pt) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r x)
  have m : ∀ᶠ s : ℝ in 𝓝 r, (s,x) ∈ strip d.t := by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
    exact ⟨hs,trivial⟩
  have z := (has_diff d 0 (p := (r,x)) ⟨Ioo_subset_Icc_self hr,trivial⟩).comp_hasDerivAt r line m
  simpa [Function.comp_def, lin] using z.deriv

theorem terminal (x : ℝ) : U d 0 (d.t,x) = mode d.q x := by
  have hp : (d.t,x) ∈ strip d.t := ⟨right_mem_Icc.mpr d.ht.1.le,trivial⟩
  have cont : Continuous (mode d.q) := by unfold mode; fun_prop
  have z : readG d.t (V d 0) (d.t,x) = fun h => mode d.q ((col h (d.t,x) : ℝ)*h) := by
    funext h
    have eq : row d.t h (d.t,x) = 0 := by simp [row, idx]
    rw [readG, eq] <;> rfl
  apply tendsto_nhds_unique (ulim d 0 hp)
  rw [z]
  exact (cont.tendsto x).comp (col_lim (d.t,x))

end OMA.LsvGrid
end

open OMA.LsvGrid in
theorem OMA.solution : OMA.R_finance_calibrated_lsv_wellposed_R1.H2 := by
  intro T a b hT ha _ σ hs t ht q
  let d : OMA.LsvGrid.Data := ⟨T,a,b,σ,t,(q:ℝ),hT,ha,hs,ht⟩
  refine ⟨U d 0, terminal d, two d, ?_, ?_⟩
  · obtain ⟨A,hA⟩ := trace_bounded (val_bd d) 0
    obtain ⟨B,hB⟩ := trace_bounded (val_bd d) 1
    obtain ⟨C,hC⟩ := trace_bounded (val_bd d) 2
    refine ⟨max A (max B C), fun r hr x => ?_⟩
    have p : (r,x) ∈ strip d.t := ⟨hr,trivial⟩
    rw [space_eq d hr 0, space_eq d hr 1]
    exact ⟨(hA _ p).trans (le_max_left ..),
      (hB _ p).trans ((le_max_left ..).trans (le_max_right ..)),
      (hC _ p).trans ((le_max_right ..).trans (le_max_right ..))⟩
  · intro r hr x
    have h : r ∈ Set.Icc 0 d.t := Set.Ioo_subset_Icc_self hr
    rw [time_eq d hr, space_eq d h 0, space_eq d h 1,
      equation d (p := (r,x)) ⟨h,trivial⟩]
    exact neg_add_cancel _

