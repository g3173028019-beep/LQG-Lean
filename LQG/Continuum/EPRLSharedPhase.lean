import LQG.SpinFoam.ProjectivePropagator
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Common internal phases in the Lorentzian EPRL kernel

A shared ket and the reverse dual use one phase per physical incidence.
We first sew the actual kernels, including the power 2j. In the
continuous-spin action a branch of log is needed. We work with the
original ratios to the fixed reference, close to one, and prove a
neighborhood identity before differentiating. No global logarithm rule
is used. The Hessian below is the second real Fréchet derivative.

The incidence input is a permutation of the two lists of physical keys,
exactly the type of the native 40-row incidence lemma. This result
does not identify two independently chosen boundary charts.
-/
namespace LQG.SpinFoam.SharedPhase
noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate BigOperators
set_option maxHeartbeats 600000

def dual (z : Spinor) : Spinor := (conj z.2, -conj z.1)
def ray (z : Spinor) : Spinor := scale (↑((Real.sqrt (sizeSq z))⁻¹):ℂ) z

theorem dual_phase (c : ℂ) (z : Spinor) : dual (scale c z) = scale (conj c) (dual z) := by
  apply Prod.ext <;> simp [dual, scale]

theorem dual_phase_unit (c : ℂ) (hc : normSq c = 1) (z : Spinor) :
    dual (scale c z) = scale c⁻¹ (dual z) := by
  have hz : conj c * c = 1 := by rw [← normSq_eq_conj_mul_self, hc, ofReal_one]
  rw [dual_phase, show conj c = c⁻¹ from eq_inv_of_mul_eq_one_left hz]

theorem phase_kernel (n : ℕ) (p : ℝ) (a b ξ η : Spinor) (c d : ℂ) :
    coherentKernel n p a b (scale c ξ) (scale d⁻¹ η) =
      (c / d)^n * coherentKernel n p a b ξ η := by
  have h : antipode (scale d⁻¹ η) = scale (conj d⁻¹) (antipode η) := by
    apply Prod.ext <;> simp [antipode,scale]
  have he : angular a b (scale c ξ) (scale d⁻¹ η) = c / d * angular a b ξ η := by
    unfold angular
    rw [h, herm_scale_left, herm_scale_right, conj_conj]
    simp only [div_eq_mul_inv]
    ring
  rw [coherentKernel, he, mul_pow, coherentKernel]
  ring

/-- Both contributions may depend on all physical parameters. -/
theorem glued_pair (γ : ℝ) (n : ℕ) (X Y Z W : Frame)
    (z w ξ η ξ' η' : Spinor) (c : ℂ) (hc : c ≠ 0) :
    eprlIntegrand γ n X Y z (scale c ξ) η *
      eprlIntegrand γ n Z W w ξ' (scale c⁻¹ η') =
    eprlIntegrand γ n X Y z ξ η * eprlIntegrand γ n Z W w ξ' η' := by
  have one (v : Spinor) : scale 1 v = v := by simp [scale]
  unfold eprlIntegrand
  have a := phase_kernel n (γ*((n:ℝ)/2)) (transport X z) (transport Y z) ξ η c 1
  have b := phase_kernel n (γ*((n:ℝ)/2)) (transport Z w) (transport W w) ξ' η' 1 c
  rw [inv_one,one,div_one] at a
  rw [one,one_div,inv_pow] at b
  rw [a,b,mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]

private theorem overlap {z : Spinor} (h : z ≠ (0,0)) :
    herm z (ray z) = (Real.sqrt (sizeSq z):ℂ) := by
  have hs : herm z z = (sizeSq z : ℂ) := by
    simp only [herm,sizeSq,ofReal_add,normSq_eq_conj_mul_self]
  rw [ray,herm_scale_right,hs,← ofReal_mul]
  apply congrArg (fun x : ℝ => (x:ℂ))
  rw [← Real.sq_sqrt (sizeSq_nonneg z)] at ⊢
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos.mpr (sizeSq_pos h)).ne']

theorem aligned {a b : Spinor} (ha : a ≠ (0,0)) (hb : b ≠ (0,0)) :
    angular a b (ray a) (dual (ray b)) = 1 := by
  have hh : herm (ray b) b = (Real.sqrt (sizeSq b):ℂ) := by
    rw [herm_swap,overlap hb,conj_ofReal]
  have hh' : antipode (dual (ray b)) = ray b := by simp [antipode,dual]
  rw [angular,hh',overlap ha,hh,← ofReal_mul,Real.sqrt_mul (sizeSq_nonneg _)]
  apply div_self
  exact_mod_cast (mul_pos (Real.sqrt_pos.mpr (sizeSq_pos ha))
    (Real.sqrt_pos.mpr (sizeSq_pos hb))).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The ordinary branch around the fixed reference, with the common
phase normalized by its own reference value. -/
theorem log_germ {A c d : E → ℂ}
    (ha : ContinuousAt A 0) (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (a0 : A 0 = 1) (c0 : c 0 = 1) (d0 : d 0 = 1) :
    ∀ᶠ x in 𝓝 (0:E), log (c x / d x * A x) =
      log (A x) + (log (c x) - log (d x)) := by
  let F := fun x => log (A x) + (log (c x) - log (d x))
  have hF : ContinuousAt F 0 :=
    (ha.clog (a0.symm ▸ one_mem_slitPlane)).add
      ((hc.clog (c0.symm ▸ one_mem_slitPlane)).sub (hd.clog (d0.symm ▸ one_mem_slitPlane)))
  have hz : F 0 = 0 := by simp [F,a0,c0,d0]
  have hi : ContinuousAt (fun x => (F x).im) 0 := continuous_im.continuousAt.comp hF
  have h1 : ∀ᶠ x in 𝓝 (0:E), -Real.pi < (F x).im :=
    continuousAt_const.eventually_lt hi (by rw [hz]; simpa using Real.pi_pos)
  have h2 : ∀ᶠ x in 𝓝 (0:E), (F x).im < Real.pi :=
    hi.eventually_lt continuousAt_const (by rw [hz]; simpa using Real.pi_pos)
  filter_upwards [h1,h2,ha.eventually_ne (by rw [a0]; exact one_ne_zero),
    hc.eventually_ne (by rw [c0]; exact one_ne_zero),
    hd.eventually_ne (by rw [d0]; exact one_ne_zero)] with x hL hR hA hC hD
  have eq : exp (F x) = c x / d x * A x := by
    unfold F
    rw [exp_add, exp_sub, exp_log hA,exp_log hC,exp_log hD,mul_comm]
  rw [← eq,log_exp hL hR.le]

variable {ι κ : Type*}

/-- A single phase is indexed by the physical endpoint. The opposite
incidence receives its inverse, not an additional choice. -/
def rephase (K : ι → E → ℂ) (src dst : ι → κ) (u : κ → E → ℂ) (i : ι) (x : E) : ℂ :=
  u (src i) x / u (dst i) x * K i x

/-- Local continuous-spin convention: twice the common spin times
the fixed-reference principal logarithm, summed around a face. -/
def faceAction (es : List ι) (J : E → ℝ) (K : ι → E → ℂ) (x : E) : ℂ :=
  (2 * J x) • (es.map fun i => log (K i x / K i 0)).sum

private theorem sum_correction (es : List ι) (src dst : ι → κ)
    (p : κ → ℂ) (a b : ι → ℂ)
    (h : ∀ i ∈ es, b i = a i + (p (src i) - p (dst i))) :
    (es.map b).sum = (es.map a).sum +
      (((es.map src).map p).sum - ((es.map dst).map p).sum) := by
  induction es with
  | nil => simp
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    simp only [List.map_cons,List.sum_cons,hi,ht]
    ring

omit [NormedSpace ℝ E] in
theorem face_germ (es : List ι) (src dst : ι → κ)
    (sewn : (es.map src).Perm (es.map dst)) (J : E → ℝ)
    (K : ι → E → ℂ) (u : κ → E → ℂ)
    (hk : ∀ i ∈ es, ContinuousAt (K i) 0)
    (hn : ∀ i ∈ es, K i 0 ≠ 0)
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    faceAction es J (rephase K src dst u) =ᶠ[𝓝 0] faceAction es J K := by
  have each (i : ι) (hi : i ∈ es) : ∀ᶠ x in 𝓝 (0:E),
      log (rephase K src dst u i x / rephase K src dst u i 0) =
      log (K i x / K i 0) + (log (u (src i) x) - log (u (dst i) x)) := by
    have d : ContinuousAt (fun x => K i x / K i 0) 0 := (hk i hi).div_const _
    filter_upwards [log_germ d (hu (src i)) (hu (dst i))
      (div_self (hn i hi)) (h0 _) (h0 _)] with x hx
    simpa only [rephase, h0,div_one,one_mul,mul_div_assoc] using hx
  have all : ∀ᶠ x in 𝓝 (0:E), ∀ i ∈ es,
      log (rephase K src dst u i x / rephase K src dst u i 0) =
      log (K i x / K i 0) + (log (u (src i) x) - log (u (dst i) x)) :=
    (es.finite_toSet.eventually_all).mpr each
  filter_upwards [all] with x hx
  have h := sum_correction es src dst (fun k => log (u k x))
    (fun i => log (K i x / K i 0))
    (fun i => log (rephase K src dst u i x / rephase K src dst u i 0)) hx
  rw [(sewn.map (fun k => log (u k x))).sum_eq,sub_self,add_zero] at h
  unfold faceAction
  rw [h]

/-- The very same real Fréchet Hessian, with moving spins, shapes,
internal SL(2,C) coordinates and mixed directions allowed. -/
def H (S : E → ℂ) := fderiv ℝ (fderiv ℝ S) 0

theorem hessian_germ {S T : E → ℂ} (h : S =ᶠ[𝓝 0] T) : H S = H T := by
  have hf : fderiv ℝ S =ᶠ[𝓝 0] fderiv ℝ T := h.fderiv
  exact hf.fderiv_eq

/-- The actual continuous-spin kernel at n = 1, p = γ/2. -/
def raw (γ : ℝ) (a b ξ η : ι → E → Spinor) (i : ι) (x : E) : ℂ :=
  coherentKernel 1 (γ/2) (a i x) (b i x) (ξ i x) (η i x)

theorem actual_shared_hessian (es : List ι) (src dst : ι → κ)
    (sewn : (es.map src).Perm (es.map dst)) (J : E → ℝ)
    (γ : ℝ) (a b ξ η : ι → E → Spinor) (u : κ → E → ℂ)
    (hk : ∀ i ∈ es, ContinuousAt (raw γ a b ξ η i) 0)
    (hn : ∀ i ∈ es, raw γ a b ξ η i 0 ≠ 0)
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    H (faceAction es J (raw γ a b
      (fun i x => scale (u (src i) x) (ξ i x))
      (fun i x => scale (u (dst i) x)⁻¹ (η i x)))) =
    H (faceAction es J (raw γ a b ξ η)) := by
  have e : raw γ a b (fun i x => scale (u (src i) x) (ξ i x))
      (fun i x => scale (u (dst i) x)⁻¹ (η i x)) =
      rephase (raw γ a b ξ η) src dst u := by
    funext i x
    simp only [raw,rephase,phase_kernel,pow_one]
  rw [e]
  exact hessian_germ (face_germ es src dst sewn J _ u hk hn hu h0)


/-- The ket is the normalized transported ray, the reverse ket its
anti-linear dual. An SL(2,C) chart supplies a,b via transport X z and
transport Y z. The rapidity is read from norms, with its orientation. -/
def boost (a b : Spinor) : ℝ := Real.log (sizeSq b / sizeSq a)

def alignedK (γ : ℝ) (a b : ι → E → Spinor) : ι → E → ℂ :=
  raw γ a b (fun i x => ray (a i x)) (fun i x => dual (ray (b i x)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem eval_alignedK (γ : ℝ) (a b : ι → E → Spinor)
    (i : ι) (x : E) (ha : a i x ≠ (0,0)) (hb : b i x ≠ (0,0)) :
    alignedK γ a b i x = exp (((γ/2 * boost (a i x) (b i x) : ℝ):ℂ) * I) := by
  simp only [alignedK, raw, coherentKernel, aligned ha hb, one_pow, mul_one, boost]

def sharedK (γ : ℝ) (a b : ι → E → Spinor) (src dst : ι → κ) (u : κ → E → ℂ) :=
  raw γ a b (fun i x => scale (u (src i) x) (ray (a i x)))
    (fun i x => scale (u (dst i) x)⁻¹ (dual (ray (b i x))))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem phase_exact (γ : ℝ) (a b : ι → E → Spinor)
    (src dst : ι → κ) (u : κ → E → ℂ) :
    sharedK γ a b src dst u = rephase (alignedK γ a b) src dst u := by
  funext i x
  simp only [sharedK,raw,phase_kernel,pow_one,rephase,alignedK]

def angleJet (γ : ℝ) (a b : ι → E → Spinor) (i : ι) (x : E) : ℂ :=
  ((γ/2 * (boost (a i x) (b i x) - boost (a i 0) (b i 0)) : ℝ):ℂ) * I

omit [NormedSpace ℝ E] in
private theorem one_wedge_germ (γ : ℝ) (a b : ι → E → Spinor) (i : ι)
    (ha : ContinuousAt (a i) 0) (hb : ContinuousAt (b i) 0)
    (na : a i 0 ≠ (0,0)) (nb : b i 0 ≠ (0,0)) :
    ContinuousAt (alignedK γ a b i) 0 ∧ alignedK γ a b i 0 ≠ 0 ∧
    ∀ᶠ x in 𝓝 (0:E), log (alignedK γ a b i x / alignedK γ a b i 0) = angleJet γ a b i x := by
  have normCont : Continuous (fun v : Spinor => sizeSq v) := by
    unfold sizeSq
    fun_prop
  have hA := normCont.continuousAt.comp ha
  have hB := normCont.continuousAt.comp hb
  have hθ : ContinuousAt (fun x => boost (a i x) (b i x)) 0 :=
    (hB.div hA (sizeSq_pos na).ne').log (div_pos (sizeSq_pos nb) (sizeSq_pos na)).ne'
  have e : alignedK γ a b i =ᶠ[𝓝 0]
      (fun x => exp (((γ/2 * boost (a i x) (b i x) : ℝ):ℂ) * I)) := by
    filter_upwards [ha.eventually_ne na,hb.eventually_ne nb] with x hx hy
    exact eval_alignedK γ a b i x hx hy
  have ce : ContinuousAt (fun x => exp (((γ/2 * boost (a i x) (b i x) : ℝ):ℂ) * I)) 0 :=
    ((continuous_ofReal.continuousAt.comp (continuousAt_const.mul hθ)).mul continuousAt_const).cexp
  have zero : angleJet γ a b i 0 = 0 := by simp [angleJet]
  have ci : ContinuousAt (fun x => (angleJet γ a b i x).im) 0 :=
    continuous_im.continuousAt.comp
      ((continuous_ofReal.continuousAt.comp (continuousAt_const.mul
        (hθ.sub continuousAt_const))).mul continuousAt_const)
  have lo : ∀ᶠ x in 𝓝 (0:E), -Real.pi < (angleJet γ a b i x).im :=
    continuousAt_const.eventually_lt ci (by rw [zero]; simpa using Real.pi_pos)
  have hi : ∀ᶠ x in 𝓝 (0:E), (angleJet γ a b i x).im < Real.pi :=
    ci.eventually_lt continuousAt_const (by rw [zero]; simpa using Real.pi_pos)
  refine ⟨ce.congr e.symm, by rw [e.self_of_nhds]; exact exp_ne_zero _, ?_⟩
  filter_upwards [lo,hi,e] with x hl hu he
  rw [he, e.self_of_nhds, ← exp_sub, ← log_exp hl hu.le]
  congr 2
  unfold angleJet
  push_cast
  ring

omit [NormedSpace ℝ E] in
/-- Local identity for the *whole* moving face, including the moving spin.
Both logarithms use the unperturbed reference. -/
theorem action_on_shared_lifts (es : List ι) (src dst : ι → κ)
    (sewn : (es.map src).Perm (es.map dst)) (J : E → ℝ) (γ : ℝ)
    (a b : ι → E → Spinor) (u : κ → E → ℂ)
    (ha : ∀ i ∈ es, ContinuousAt (a i) 0) (hb : ∀ i ∈ es, ContinuousAt (b i) 0)
    (na : ∀ i ∈ es, a i 0 ≠ (0,0)) (nb : ∀ i ∈ es, b i 0 ≠ (0,0))
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    faceAction es J (sharedK γ a b src dst u) =ᶠ[𝓝 0]
      fun x => (2*J x) • (es.map (fun i => angleJet γ a b i x)).sum := by
  have he := fun i (hi : i ∈ es) => one_wedge_germ γ a b i (ha i hi) (hb i hi) (na i hi) (nb i hi)
  rw [phase_exact]
  refine (face_germ es src dst sewn J (alignedK γ a b) u
    (fun i hi => (he i hi).1) (fun i hi => (he i hi).2.1) hu h0).trans ?_
  have all : ∀ᶠ x in 𝓝 (0:E), ∀ i ∈ es,
      log (alignedK γ a b i x / alignedK γ a b i 0) = angleJet γ a b i x :=
    (es.finite_toSet.eventually_all).mpr (fun i hi => (he i hi).2.2)
  filter_upwards [all] with x hx
  unfold faceAction
  rw [List.map_congr_left hx]

/-- Literal derivative with respect to the one common physical spin,
at the value of the spin along a varying geometry. -/
def spinRow (es : List ι) (J : E → ℝ) (K : ι → E → ℂ) (x : E) : ℂ :=
  deriv (fun j : ℝ => faceAction es (fun _ => j) K x) (J x)

omit [NormedSpace ℝ E] in
theorem spinRow_value (es : List ι) (J : E → ℝ) (K : ι → E → ℂ) (x : E) :
    spinRow es J K x = faceAction es (fun _ => 1) K x := by
  let m := (es.map fun i => log (K i x / K i 0)).sum
  have h := ((hasDerivAt_id' (J x)).const_mul 2).smul_const m
  unfold spinRow faceAction
  exact h.deriv

/-- The mixed derivative of the sewn fixed-reference action.
The argument uses no derivative hypothesis about the remaining shape rows. -/
theorem spinRow_on_shared_lifts (es : List ι) (src dst : ι → κ)
    (sewn : (es.map src).Perm (es.map dst)) (J : ℝ → ℝ) (γ : ℝ)
    (a b : ι → ℝ → Spinor) (u : κ → ℝ → ℂ)
    (ha : ∀ i ∈ es, ContinuousAt (a i) 0) (hb : ∀ i ∈ es, ContinuousAt (b i) 0)
    (na : ∀ i ∈ es, a i 0 ≠ (0,0)) (nb : ∀ i ∈ es, b i 0 ≠ (0,0))
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1)
    (d : ι → ℝ) (hd : ∀ i ∈ es, HasDerivAt (fun t => boost (a i t) (b i t)) (d i) 0) :
    HasDerivAt (spinRow es J (sharedK γ a b src dst u))
      ((I*(γ:ℂ)) * ((es.map d).sum : ℝ)) 0 := by
  have eq : spinRow es J (sharedK γ a b src dst u) =ᶠ[𝓝 0]
      fun x => (2:ℂ) * (es.map (fun i => angleJet γ a b i x)).sum := by
    filter_upwards [action_on_shared_lifts es src dst sewn (fun _ => 1) γ a b u ha hb na nb hu h0]
      with x hx
    rw [spinRow_value,hx]
    simp [Complex.real_smul]
  have sumJet (l : List ι) (sub : ∀ i ∈ l, i ∈ es) :
      HasDerivAt (fun t => (l.map (fun i => angleJet γ a b i t)).sum)
        ((I*(γ:ℂ)/2) * ((l.map d).sum : ℝ)) 0 := by
    induction l with
    | nil => simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    | cons i is ih =>
      have hi := (((((hd i (sub i (by simp))).sub_const (boost (a i 0) (b i 0))).const_mul
        (γ/2)).ofReal_comp).mul_const I)
      have hs := ih (fun k hk => sub k (by simp [hk]))
      simp only [List.map_cons,List.sum_cons]
      apply (hi.fun_add hs).congr_deriv
      push_cast
      ring
  apply ((sumJet es (fun _ h => h)).const_mul (2:ℂ) |>.congr_of_eventuallyEq eq).congr_deriv
  ring

/- The following namespace replays the native incidence calculation only.
   The finite declarations are copied from the CP18 + 05:40 production
   files, with the irrelevant determinant certificates projected to their
   actual ordering column. This keeps the phase proof independent of the
   large stationary-point import graph. -/
namespace Cell
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def tr : List (Nat × Nat × Nat) :=
 [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),
  (1,2,3),(1,2,4),(1,3,4),(2,3,4)]
def bm (m i : Nat) : Int := Int.ofNat ((m / 2^i) % 2)
def actualRows : List (Nat × Nat) := [(1,4),(1,8),(1,10),(1,12),(2,1),(2,5),(2,8),(2,9),(2,13),(3,8),(4,1),(4,2),(4,3),(4,9),(4,10),(4,11),(5,2),(5,8),(5,10),(6,1),(6,9),(8,1),(8,2),(8,3),(8,4),(8,5),(8,6),(8,7),(9,2),(9,4),(9,6),(10,1),(10,4),(10,5),(11,4),(12,1),(12,2),(12,3),(13,2),(14,1)]
def realRow (i:Fin 40) : ℕ×ℕ := actualRows[i.val]!
abbrev TetInc := Fin 120
abbrev TriInc := Fin 240
def vertexTable : List (List Nat) := [[0,1,3,7,15],[0,1,3,11,15],[0,1,5,7,15],[0,1,5,13,15],[0,1,9,11,15],[0,1,9,13,15],[0,2,3,7,15],[0,2,3,11,15],[0,2,6,7,15],[0,2,6,14,15],[0,2,10,11,15],[0,2,10,14,15],[0,4,5,7,15],[0,4,5,13,15],[0,4,6,7,15],[0,4,6,14,15],[0,4,12,13,15],[0,4,12,14,15],[0,8,9,11,15],[0,8,9,13,15],[0,8,10,11,15],[0,8,10,14,15],[0,8,12,13,15],[0,8,12,14,15]]
def flagVertices (f:Nat) : List Nat := vertexTable[f]!
def tetVertices (i:TetInc) : List Nat := (flagVertices (i.val/5)).eraseIdx (i.val%5)
def tetType (i:TetInc) : Nat×Nat×Nat :=
  let v:=tetVertices i
  (v[1]!-v[0]!,v[2]!-v[1]!,v[3]!-v[2]!)
def triType (i:TriInc) : Nat×Nat :=
  let (a,b,c):=tr[i.val%10]!
  let v:=flagVertices (i.val/10)
  (v[b]!-v[a]!,v[c]!-v[b]!)
def triBase (i:TriInc) : Nat := (flagVertices (i.val/10))[(tr[i.val%10]!).1]!
def tetTypes : List (Nat×Nat×Nat) := [(1, 2, 4), (1, 2, 8), (1, 2, 12), (1, 4, 2), (1, 4, 8), (1, 4, 10), (1, 6, 8), (1, 8, 2), (1, 8, 4), (1, 8, 6), (1, 10, 4), (1, 12, 2), (2, 1, 4), (2, 1, 8), (2, 1, 12), (2, 4, 1), (2, 4, 8), (2, 4, 9), (2, 5, 8), (2, 8, 1), (2, 8, 4), (2, 8, 5), (2, 9, 4), (2, 12, 1), (3, 4, 8), (3, 8, 4), (4, 1, 2), (4, 1, 8), (4, 1, 10), (4, 2, 1), (4, 2, 8), (4, 2, 9), (4, 3, 8), (4, 8, 1), (4, 8, 2), (4, 8, 3), (4, 9, 2), (4, 10, 1), (5, 2, 8), (5, 8, 2), (6, 1, 8), (6, 8, 1), (8, 1, 2), (8, 1, 4), (8, 1, 6), (8, 2, 1), (8, 2, 4), (8, 2, 5), (8, 3, 4), (8, 4, 1), (8, 4, 2), (8, 4, 3), (8, 5, 2), (8, 6, 1), (9, 2, 4), (9, 4, 2), (10, 1, 4), (10, 4, 1), (12, 1, 2), (12, 2, 1)]
def triInc (f:Fin 24) (i:Fin 10) : TriInc := Fin.ofNat 240 (10*f.val+i.val)
def tetInc (f:Fin 24) (i:Fin 5) : TetInc := Fin.ofNat 120 (5*f.val+i.val)
def tetSlot (t:TetInc) : Fin 60 := Fin.ofNat 60 (tetTypes.idxOf (tetType t))
structure Point where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, BEq, Repr, Inhabited
def pzero : Point := ⟨0,0,0,0⟩
def padd (p q : Point) : Point := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def pneg (p : Point) : Point := ⟨-p.a,-p.b,-p.c,-p.d⟩
def axis (k : Nat) : Point :=
  match k with
  | 0 => ⟨1,0,0,0⟩
  | 1 => ⟨0,1,0,0⟩
  | 2 => ⟨0,0,1,0⟩
  | _ => ⟨0,0,0,1⟩
def maskPoint (m : Nat) : Point := ⟨bm m 0,bm m 1,bm m 2,bm m 3⟩
structure Flag where
  order : List Nat
  vs : List Point
  deriving Repr, Inhabited
def flag (base : Point) (s : List Nat) : Flag :=
  ⟨s,s.foldl (fun vv i => vv ++ [padd vv.getLast! (axis i)]) [base]⟩
def faceVertices (a b : Nat) : List Point :=
  [pzero,maskPoint a,maskPoint (a+b)]
def otherVertices (a b : Nat) (f : Flag) : List Nat :=
  (List.range 5).filter (fun k => !(faceVertices a b).contains f.vs[k]!)
def det3I (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4I (p q r s : Point) : Int :=
  p.a*det3I q.b r.b s.b q.c r.c s.c q.d r.d s.d -
  q.a*det3I p.b r.b s.b p.c r.c s.c p.d r.d s.d +
  r.a*det3I p.b q.b s.b p.c q.c s.c p.d q.d s.d -
  s.a*det3I p.b q.b r.b p.c q.c r.c p.d q.d r.d
def pointChartI (p : Point) : Point := ⟨p.a,p.b-3*p.a,p.c-5*p.a,p.d-7*p.a⟩
def extraPairI (a b : Nat) (f : Flag) : Nat × Nat :=
  let k := (otherVertices a b f)[0]!
  let l := (otherVertices a b f)[1]!
  if det4I (pointChartI (maskPoint a)) (pointChartI (maskPoint (a+b)))
      (pointChartI f.vs[k]!) (pointChartI f.vs[l]!) < 0 then (l,k) else (k,l)
def orders : List (List Nat) := [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]
def localOrder (f : Fin 24) := orders[f.val]!
def translatedFlag (f:Fin 24) (i:Fin 10):Flag :=
  flag (pneg (maskPoint (triBase (triInc f i)))) (localOrder f)
def tetraFaceLocal (t:TetInc) (j:Fin 4) : Fin 10 :=
  let v:=((List.range 5).eraseIdx (t.val%5)).eraseIdx j.val
  Fin.ofNat 10 (tr.idxOf (v[0]!,v[1]!,v[2]!))
abbrev PhaseKey := Fin 60×Fin 4
def phaseTet (f:Fin 24) (i:Fin 10) (incoming:Bool):TetInc:=
  let r:=triType (triInc f i)
  let p:=extraPairI r.1 r.2 (translatedFlag f i)
  tetInc f (Fin.ofNat 5 (if incoming then p.2 else p.1))
def phaseFaceIdx (f:Fin 24) (i:Fin 10) (incoming:Bool):Fin 4:=
  Fin.ofNat 4 ((List.finRange 4).findIdx (fun k=>tetraFaceLocal (phaseTet f i incoming) k==i))
def phaseKey (f:Fin 24) (i:Fin 10) (incoming:Bool):PhaseKey :=
  (tetSlot (phaseTet f i incoming),phaseFaceIdx f i incoming)
def phaseKeys (r:Fin 40) (incoming:Bool):List PhaseKey :=
  (List.finRange 24).flatMap fun f=>(List.finRange 10).filterMap fun i=>
    if triType (triInc f i)=realRow r then some (phaseKey f i incoming) else none

abbrev Occ := Fin 24 × Fin 10
def visits (r : Fin 40) : List Occ :=
  (List.finRange 24).flatMap fun f => (List.finRange 10).filterMap fun i =>
    if triType (triInc f i) = realRow r then some (f,i) else none
def src (w : Occ) := phaseKey w.1 w.2 true
def dst (w : Occ) := phaseKey w.1 w.2 false

theorem native_pairing :
    ∀ r : Fin 40, ((visits r).map src).Perm ((visits r).map dst) := by
  decide +kernel

theorem native_hessian (r : Fin 40) (J : E → ℝ) (γ : ℝ)
    (a b : Occ → E → Spinor) (u : PhaseKey → E → ℂ)
    (ha : ∀ i ∈ visits r, ContinuousAt (a i) 0)
    (hb : ∀ i ∈ visits r, ContinuousAt (b i) 0)
    (na : ∀ i ∈ visits r, a i 0 ≠ (0,0))
    (nb : ∀ i ∈ visits r, b i 0 ≠ (0,0))
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    H (faceAction (visits r) J (sharedK γ a b src dst u)) =
    H (fun x => (2*J x) • ((visits r).map (fun i => angleJet γ a b i x)).sum) :=
  hessian_germ (action_on_shared_lifts _ _ _ (native_pairing r) J γ a b u ha hb na nb hu h0)


/-- Direct mixed row, computed from the rates of the two squared norms.
There is no angular derivative, phase-velocity datum or prescribed
deficit among the arguments. The classical paths need only be
continuous at the reference with differentiable squared norms. -/
def relativeRate (a b : Occ → ℝ → Spinor) (i : Occ) : ℝ :=
  deriv (fun t => sizeSq (b i t)) 0 / sizeSq (b i 0) -
  deriv (fun t => sizeSq (a i t)) 0 / sizeSq (a i 0)

theorem native_spin_row (r : Fin 40) (J : ℝ → ℝ) (γ : ℝ)
    (a b : Occ → ℝ → Spinor) (u : PhaseKey → ℝ → ℂ)
    (ha : ∀ i ∈ visits r, ContinuousAt (a i) 0)
    (hb : ∀ i ∈ visits r, ContinuousAt (b i) 0)
    (na : ∀ i ∈ visits r, a i 0 ≠ (0,0))
    (nb : ∀ i ∈ visits r, b i 0 ≠ (0,0))
    (da : ∀ i ∈ visits r, DifferentiableAt ℝ (fun t => sizeSq (a i t)) 0)
    (db : ∀ i ∈ visits r, DifferentiableAt ℝ (fun t => sizeSq (b i t)) 0)
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    HasDerivAt (spinRow (visits r) J (sharedK γ a b src dst u))
      ((I*(γ:ℂ)) * (((visits r).map (relativeRate a b)).sum : ℝ)) 0 := by
  apply spinRow_on_shared_lifts _ _ _ (native_pairing r) J γ a b u ha hb na nb hu h0
  intro i hi
  have hA := da i hi
  have hB := db i hi
  have a0 := (sizeSq_pos (na i hi)).ne'
  have b0 := (sizeSq_pos (nb i hi)).ne'
  have hl := (hB.hasDerivAt.log b0).fun_sub (hA.hasDerivAt.log a0)
  apply hl.congr_of_eventuallyEq
  filter_upwards [hA.continuousAt.eventually_ne a0, hB.continuousAt.eventually_ne b0] with t at' bt'
  exact Real.log_div bt' at'


/-- The ten pinned triangles precede the forty optical rows, in the
order used by EPRLFixedAreaComplement.pinTriangles. -/
def pinTriangles : List (Nat × Nat) :=
  [(1,2),(1,6),(1,14),(3,4),(3,12),(7,8),(2,4),(2,12),(6,8),(4,8)]
def allFaces (r : Fin 50) := (pinTriangles ++ actualRows)[r.val]!
def allVisits (r : Fin 50) : List Occ :=
  (List.finRange 24).flatMap fun f => (List.finRange 10).filterMap fun i =>
    if triType (triInc f i) = allFaces r then some (f,i) else none

theorem cell_pairing : ∀ r : Fin 50,
    allVisits r ≠ [] ∧ ((allVisits r).map src).Perm ((allVisits r).map dst) := by
  decide +kernel

theorem cell_exhaustive : ∀ i : Occ,
    (((List.finRange 50).flatMap allVisits).count i) = 1 := by
  decide +kernel

def cellAction (J : Fin 50 → E → ℝ) (K : Occ → E → ℂ) (x : E) : ℂ :=
  ∑ r : Fin 50, faceAction (allVisits r) (J r) K x

omit [NormedSpace ℝ E] in
/-- The original unaligned coherent integrand. No angular stationarity
or projected branch is used to cancel the common internal phase. -/
theorem whole_cell_germ (J : Fin 50 → E → ℝ) (γ : ℝ)
    (a b ξ η : Occ → E → Spinor) (u : PhaseKey → E → ℂ)
    (hk : ∀ i, ContinuousAt (raw γ a b ξ η i) 0)
    (hn : ∀ i, raw γ a b ξ η i 0 ≠ 0)
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    cellAction J (raw γ a b
      (fun i x => scale (u (src i) x) (ξ i x))
      (fun i x => scale (u (dst i) x)⁻¹ (η i x))) =ᶠ[𝓝 0]
    cellAction J (raw γ a b ξ η) := by
  let K := raw γ a b ξ η
  have eq : raw γ a b (fun i x => scale (u (src i) x) (ξ i x))
      (fun i x => scale (u (dst i) x)⁻¹ (η i x)) = rephase K src dst u := by
    funext i x
    simp only [K,raw,rephase,phase_kernel,pow_one]
  rw [eq]
  have all : ∀ᶠ x in 𝓝 (0:E), ∀ r : Fin 50,
      faceAction (allVisits r) (J r) (rephase K src dst u) x =
      faceAction (allVisits r) (J r) K x :=
    Filter.eventually_all.mpr fun r => face_germ (allVisits r) src dst (cell_pairing r).2
      (J r) K u (fun i _ => hk i) (fun i _ => hn i) hu h0
  filter_upwards [all] with x h
  exact Finset.sum_congr rfl fun r _ => h r

/-- Blocks read in the same coordinates, with the test direction in
the row. This ordering agrees with physicalLocalSchur. -/
def block {α β : Type*} (S : E → ℂ) (rows : α → E) (cols : β → E) :
    Matrix α β ℂ := fun i j => H S (cols j) (rows i)

def reduced {α β : Type*} [Fintype α] [DecidableEq α]
    (S : E → ℂ) (internal : α → E) (boundary : β → E) : Matrix β β ℂ :=
  block S boundary boundary -
    block S boundary internal * (block S internal internal)⁻¹ * block S internal boundary

theorem whole_cell_schur {α β : Type*} [Fintype α] [DecidableEq α]
    (internal : α → E) (boundary : β → E)
    (J : Fin 50 → E → ℝ) (γ : ℝ)
    (a b ξ η : Occ → E → Spinor) (u : PhaseKey → E → ℂ)
    (hk : ∀ i, ContinuousAt (raw γ a b ξ η i) 0)
    (hn : ∀ i, raw γ a b ξ η i 0 ≠ 0)
    (hu : ∀ k, ContinuousAt (u k) 0) (h0 : ∀ k, u k 0 = 1) :
    reduced (cellAction J (raw γ a b
      (fun i x => scale (u (src i) x) (ξ i x))
      (fun i x => scale (u (dst i) x)⁻¹ (η i x)))) internal boundary =
    reduced (cellAction J (raw γ a b ξ η)) internal boundary := by
  have h := hessian_germ (whole_cell_germ J γ a b ξ η u hk hn hu h0)
  unfold reduced block
  rw [h]

end Cell
#print axioms Cell.cell_pairing
#print axioms Cell.cell_exhaustive
#print axioms Cell.whole_cell_schur
#print axioms glued_pair
#print axioms actual_shared_hessian
#print axioms Cell.native_pairing
#print axioms Cell.native_hessian
#print axioms Cell.native_spin_row

end
end LQG.SpinFoam.SharedPhase
