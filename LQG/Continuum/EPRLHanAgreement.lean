import LQG.SpinFoam.ProjectivePropagator
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import LQG.Continuum.EPRLSharedPhase
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import LQG.Continuum.EPRLNativeFaceJet
import LQG.Continuum.EPRLNativeActualSchurMetricLift
import LQG.Continuum.EPRLNativeSpinPhaseSplit
import LQG.Continuum.EPRLNativeActualFullMetric
import LQG.Continuum.EPRLNativeActualGlobalInverse
import LQG.Continuum.EPRLNativeMetricForwardSewing
import LQG.Continuum.EPRLNativeGeometricSewnRows

/-! # Holonomy and LocalAgreement on the forty unpinned hinges
Read han_local_agreement and han_physical_inverse for the endpoints.
The proof follows Han et al., arXiv:2611.25033, Appendix G, on a geometric
branch. ReggeFamily states exactly what needs to be realized by the
chosen stationary charts. There is no assumption of a phase potential,
a vanishing loop residual, or a prescribed spin row. -/

/- Geometry -/
/-!
The spin-cover step in Han et al., Appendix G, (G4)–(G5).
A spacelike triangle is represented by two Hermitian edge matrices.
The proof works before choosing a frame that diagonalizes the holonomy.
-/
namespace LQG.SpinFoam.HanGeometry
noncomputable section
open Matrix Complex Filter
open scoped Matrix ComplexConjugate Topology
set_option maxHeartbeats 500000

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def mv (M : Mat) (z : Spinor) : Spinor :=
  (M 0 0 * z.1 + M 0 1 * z.2, M 1 0 * z.1 + M 1 1 * z.2)

lemma mv_mul (P Q : Mat) (z : Spinor) : mv (P * Q) z = mv P (mv Q z) := by
  apply Prod.ext <;> simp [mv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mv_scale (P : Mat) (c : ℂ) (z : Spinor) :
    mv P (scale c z) = scale c (mv P z) := by
  apply Prod.ext <;> simp [mv, scale] <;> ring

lemma mv_nz (P : Mat) (z : Spinor) (hp : P.det ≠ 0) (hz : z ≠ (0,0)) :
    mv P z ≠ (0,0) := by
  intro h
  have l : P 0 0 * z.1 + P 0 1 * z.2 = 0 := congrArg Prod.fst h
  have r : P 1 0 * z.1 + P 1 1 * z.2 = 0 := congrArg Prod.snd h
  have h1 : P.det * z.1 = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination P 1 1*l - P 0 1*r
  have h2 : P.det * z.2 = 0 := by
    rw [Matrix.det_fin_two]
    linear_combination P 0 0*r - P 1 0*l
  exact hz (Prod.ext ((mul_eq_zero.mp h1).resolve_left hp) ((mul_eq_zero.mp h2).resolve_left hp))

lemma anti_transport (G : Frame) (z : Spinor) :
    mv G.val (antipode (transport G z)) = antipode z := by
  have hd : G.val 0 0 * G.val 1 1 - G.val 0 1 * G.val 1 0 = 1 :=
    (Matrix.det_fin_two _).symm.trans G.property
  apply Prod.ext <;> simp only [mv, antipode, transport, map_add, map_mul, conj_conj]
  · linear_combination -conj z.2 * hd
  · linear_combination conj z.1 * hd

lemma anti_scale (c : ℂ) (z : Spinor) : antipode (scale c z) = scale (conj c) (antipode z) := by
  apply Prod.ext <;> simp [antipode,scale]

lemma scale_cancel {z : Spinor} {c d : ℂ} (hz : z ≠ (0,0))
    (he : scale c z = scale d z) : c = d := by
  by_cases h : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun e => hz (Prod.ext h e)
    exact mul_right_cancel₀ h2 (congrArg Prod.snd he)
  · exact mul_right_cancel₀ h (congrArg Prod.fst he)

/-- One fixed non-null edge transverse to the null ray already suffices. -/
theorem transverse_eigen_real (G : Frame) (z : Spinor) (c : ℂ) (P : Mat)
    (hGP : G.val * P * G.valᴴ = P) (hp : P.det ≠ 0)
    (hz : z ≠ (0,0)) (he : transport G z = scale c z)
    (ht : herm z (mv P z) = 0) : conj c = c := by
  have hj : antipode z ≠ (0,0) := by
    intro h
    have h0 := sizeSq_antipode z
    rw [h] at h0
    exact (sizeSq_pos hz).ne (by simpa [sizeSq] using h0)
  have hdet : areaDet (antipode z) (mv P z) = 0 := by
    simp only [areaDet,antipode]
    unfold herm at ht
    linear_combination -ht
  obtain ⟨d,hd⟩ := (det_zero_iff _ _ hj).mp hdet
  have hd0 : d ≠ 0 := by
    intro h
    apply mv_nz P z hp hz
    rw [hd,h]
    simp [scale]
  have ha := anti_transport G z
  rw [he,anti_scale,mv_scale] at ha
  have hpz : mv (G.val * P * G.valᴴ) z = mv P z := congrArg (fun M : Mat => mv M z) hGP
  rw [mv_mul,mv_mul,show mv G.valᴴ z = transport G z by
    simp [mv,transport],he,mv_scale,mv_scale,hd,mv_scale] at hpz
  have hn : mv G.val (antipode z) ≠ (0,0) := mv_nz _ _ (by rw [G.property]; simp) hj
  have hcd : scale (conj c*d) (mv G.val (antipode z)) =
      scale (c*d) (mv G.val (antipode z)) := by
    calc
      _ = scale d (scale (conj c) (mv G.val (antipode z))) := by
        apply Prod.ext <;> simp [scale] <;> ring
      _ = scale d (antipode z) := by rw [ha]
      _ = scale c (scale d (mv G.val (antipode z))) := hpz.symm
      _ = _ := by apply Prod.ext <;> simp [scale,mul_assoc]
  exact mul_right_cancel₀ hd0 (scale_cancel hn hcd)

lemma real_edge (P : Mat) (z : Spinor) (hp : Pᴴ = P) :
    ((herm z (mv P z)).re : ℂ) = herm z (mv P z) := by
  have he : herm z (mv P z) = herm (mv Pᴴ z) z := by
    simp [mv,herm]
    ring
  rw [hp,herm_swap (mv P z)] at he
  have hi := congrArg Complex.im he
  apply Complex.ext
  · rfl
  · simp at hi ⊢
    linarith

/-- A two-plane whose nonzero real directions are all non-null
is enough. Orthogonality of a chosen edge to the null ray is derived. -/
theorem loop_eigen_real (G : Frame) (z : Spinor) (c : ℂ) (P Q : Mat)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hGP : G.val * P * G.valᴴ = P) (hGQ : G.val * Q * G.valᴴ = Q)
    (hspan : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ((a:ℂ) • P + (b:ℂ) • Q).det ≠ 0)
    (hz : z ≠ (0,0)) (he : transport G z = scale c z) : conj c = c := by
  by_cases hp : herm z (mv P z) = 0
  · have hdet : P.det ≠ 0 := by
      simpa using hspan 1 0 (Or.inl one_ne_zero)
    exact transverse_eigen_real G z c P hGP hdet hz he hp
  let a := (herm z (mv Q z)).re
  let b := -(herm z (mv P z)).re
  have hb : b ≠ 0 := by
    intro h
    apply hp
    rw [← real_edge P z hP]
    exact_mod_cast (neg_eq_zero.mp h)
  let R : Mat := (a:ℂ) • P + (b:ℂ) • Q
  have hGR : G.val * R * G.valᴴ = R := by
    simp only [R,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,hGP,hGQ]
  refine transverse_eigen_real G z c R hGR (hspan a b (Or.inr hb)) hz he ?_
  have lin : herm z (mv R z) =
      a * herm z (mv P z) + b * herm z (mv Q z) := by
    simp only [R,herm,mv,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [lin]
  unfold a b
  rw [Complex.ofReal_neg,real_edge P z hP,real_edge Q z hQ]
  ring

#print axioms loop_eigen_real
end
end LQG.SpinFoam.HanGeometry

/- NativeGeometry -/
/-! Two native edge vectors on each of the 50 hinge types, and an open
spacelike neighborhood. Hermitian coordinates are multiplied by 18 to
clear the common native metric denominator 324. -/
namespace LQG.SpinFoam.HanGeometry
noncomputable section
open Matrix Complex Filter SharedPhase.Cell
open scoped Matrix ComplexConjugate Topology
set_option maxHeartbeats 700000

def sizeEdge (P : Mat) : ℝ := -P.det.re
def crossEdge (P Q : Mat) : ℝ := sizeEdge (P+Q) - sizeEdge P - sizeEdge Q
def discEdge (P Q : Mat) : ℝ :=
  4 * sizeEdge P * sizeEdge Q - crossEdge P Q ^ 2

lemma size_mix (P Q : Mat) (a b : ℝ) :
    sizeEdge ((a:ℂ) • P + (b:ℂ) • Q) =
      a^2 * sizeEdge P + a*b * crossEdge P Q + b^2 * sizeEdge Q := by
  simp [crossEdge,sizeEdge,Matrix.det_fin_two,Complex.mul_re,Complex.mul_im]
  ring

theorem plane_invertible (P Q : Mat)
    (hp : 0 < sizeEdge P) (h : 0 < discEdge P Q) (a b : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) : ((a:ℂ) • P + (b:ℂ) • Q).det ≠ 0 := by
  intro hz
  have hzero : sizeEdge ((a:ℂ) • P + (b:ℂ) • Q) = 0 := by rw [sizeEdge,hz]; simp
  rw [size_mix] at hzero
  by_cases hb : b = 0
  · have ha := hab.resolve_right (not_not.mpr hb)
    rw [hb] at hzero
    simp [ha,hp.ne'] at hzero
  · have hs : (2*sizeEdge P*a + crossEdge P Q*b)^2 + discEdge P Q*b^2 = 0 := by
      unfold discEdge
      linear_combination 4 * sizeEdge P * hzero
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h (sq_pos_of_ne_zero hb))).ne' hs

def edgeMatrix (p : Point) : Mat :=
  !![9*(p.a:ℂ) + 32*(p.d:ℂ), 32*(p.b:ℂ) - I*(32*(p.c:ℂ));
     32*(p.b:ℂ) + I*(32*(p.c:ℂ)), 9*(p.a:ℂ) - 32*(p.d:ℂ)]

lemma edge_hermitian (p : Point) : (edgeMatrix p)ᴴ = edgeMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix,Matrix.conjTranspose_apply]; ring

def lengthI (p : Point) : ℤ := 1024*(p.b^2+p.c^2+p.d^2)-81*p.a^2
def mixedI (p q : Point) : ℤ := 2*(1024*(p.b*q.b+p.c*q.c+p.d*q.d)-81*p.a*q.a)

lemma edge_size (p : Point) : sizeEdge (edgeMatrix p) = (lengthI p : ℝ) := by
  simp [sizeEdge,edgeMatrix,Matrix.det_fin_two,lengthI,Complex.mul_re,Complex.mul_im]
  ring

lemma edge_cross (p q : Point) :
    crossEdge (edgeMatrix p) (edgeMatrix q) = (mixedI p q : ℝ) := by
  simp [crossEdge,sizeEdge,edgeMatrix,Matrix.det_fin_two,mixedI,Complex.mul_re,Complex.mul_im]
  ring

def edgeOne (r : Fin 50) : Point := pointChartI (maskPoint (allFaces r).1)
def edgeTwo (r : Fin 50) : Point := pointChartI (maskPoint ((allFaces r).1 + (allFaces r).2))

theorem all_spacelike : ∀ r : Fin 50,
    0 < lengthI (edgeOne r) ∧
    0 < 4 * lengthI (edgeOne r) * lengthI (edgeTwo r) - mixedI (edgeOne r) (edgeTwo r) ^ 2 := by
  decide +kernel

theorem native_spacelike (r : Fin 50) :
    0 < sizeEdge (edgeMatrix (edgeOne r)) ∧
    0 < discEdge (edgeMatrix (edgeOne r)) (edgeMatrix (edgeTwo r)) := by
  unfold discEdge
  rw [edge_size,edge_size,edge_cross]
  exact_mod_cast all_spacelike r

lemma size_cont : Continuous sizeEdge := by
  unfold sizeEdge
  simp only [Matrix.det_fin_two]
  fun_prop

lemma disc_cont {α : Type*} [TopologicalSpace α] {P Q : α → Mat} {x : α}
    (hp : ContinuousAt P x) (hq : ContinuousAt Q x) :
    ContinuousAt (fun t => discEdge (P t) (Q t)) x := by
  have h1 := size_cont.continuousAt.comp hp
  have h2 := size_cont.continuousAt.comp hq
  have h3 := size_cont.continuousAt.comp (hp.add hq)
  exact ((continuousAt_const.mul h1).mul h2).sub (((h3.sub h1).sub h2).pow 2)

theorem native_plane_near (r : Fin 50) {P Q : ℝ → Mat}
    (hp : ContinuousAt P 0) (hq : ContinuousAt Q 0)
    (h0 : P 0 = edgeMatrix (edgeOne r)) (h1 : Q 0 = edgeMatrix (edgeTwo r)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      ((a:ℂ) • P t + (b:ℂ) • Q t).det ≠ 0 := by
  have he : 0 < sizeEdge (P 0) := by rw [h0]; exact (native_spacelike r).1
  have hd : 0 < discEdge (P 0) (Q 0) := by rw [h0,h1]; exact (native_spacelike r).2
  have hs : ContinuousAt (fun t => sizeEdge (P t)) 0 := size_cont.continuousAt.comp hp
  filter_upwards [hs.eventually (lt_mem_nhds he),
    (disc_cont hp hq).eventually (lt_mem_nhds hd)] with t ht ht'
  exact plane_invertible (P t) (Q t) ht ht'

#print axioms all_spacelike
#print axioms native_plane_near
end
end LQG.SpinFoam.HanGeometry

/- Spinor -/
/-!
Han Appendix G. Recover the compact part of a closed face from the actual
angular factors. The order in hol is the order of the oriented wedges:
transport is the adjoint action on a spinor, and reverses products.
-/
namespace LQG.SpinFoam.HanSpinor
noncomputable section
open Complex Filter
open scoped ComplexConjugate Topology Matrix

structure Wedge where
  X : Frame
  Y : Frame
  z : Spinor
  ξ : Spinor
  η : Spinor

def src (e : Wedge) := e.ξ
def dst (e : Wedge) := antipode e.η
def phase (e : Wedge) := angular (transport e.X e.z) (transport e.Y e.z) e.ξ e.η
def dilation (e : Wedge) : ℝ :=
  Real.sqrt (sizeSq (transport e.Y e.z)) / Real.sqrt (sizeSq (transport e.X e.z))

def Valid (e : Wedge) : Prop :=
  e.z ≠ (0,0) ∧ sizeSq e.ξ = 1 ∧ sizeSq e.η = 1 ∧ lorentzRatio e.X e.Y e.z e.ξ e.η = 1

def Chain (v w : Spinor) : List Wedge → Prop
  | [] => v = w
  | e :: es => Valid e ∧ src e = v ∧ Chain (dst e) w es

def hol (es : List Wedge) : Frame := (es.map fun e => e.X⁻¹ * e.Y).prod

private theorem mul_transport (X Y : Frame) (z : Spinor) :
    transport (X*Y) z=transport Y (transport X z) := by
  apply Prod.ext <;> simp [transport, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

private theorem scale_scale (a b : ℂ) (z : Spinor) :
    scale a (scale b z) = scale (a*b) z := by
  simp [scale,mul_assoc]

private theorem herm_size (z : Spinor) : herm z z = (sizeSq z:ℂ) := by
  simp only [herm,sizeSq,ofReal_add,normSq_eq_conj_mul_self]

theorem step_eigen (e : Wedge) (h : Valid e) :
    transport (e.X⁻¹ * e.Y) (src e) =
    scale (phase e * (dilation e : ℂ)) (dst e) := by
  let a := transport e.X e.z
  let b := transport e.Y e.z
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ :=
    (saturated_iff_aligned e.X e.Y h.1 h.2.1 h.2.2.1).mp h.2.2.2
  have hb : sizeSq b > 0 := sizeSq_pos (transport_ne_zero _ h.1)
  have ha : sizeSq a > 0 := sizeSq_pos (transport_ne_zero _ h.1)
  have hunit : (conj d * d) * (sizeSq b:ℂ) = 1 := by
    rw [←normSq_eq_conj_mul_self,←ofReal_mul,←sizeSq_scale]
    change (sizeSq (scale d (transport e.Y e.z)):ℂ) = 1
    rw [←hd,sizeSq_antipode,h.2.2.1,ofReal_one]
  have hphase : phase e*(dilation e:ℂ)*d=c := by
    change angular a b e.ξ e.η * ((Real.sqrt (sizeSq b) / Real.sqrt (sizeSq a) : ℝ):ℂ) * d = c
    change e.ξ = scale c a at hc
    change antipode e.η = scale d b at hd
    rw [angular, hc, hd, herm_scale_right, herm_scale_left, herm_size, herm_size,
      Real.sqrt_mul ha.le, ofReal_mul, ofReal_div]
    have na : (Real.sqrt (sizeSq a):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
    have nb : (Real.sqrt (sizeSq b):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'
    have sqA : (Real.sqrt (sizeSq a):ℂ)^2 = (sizeSq a:ℂ) := by
      rw [←ofReal_pow,Real.sq_sqrt ha.le]
    field_simp
    linear_combination c * (sizeSq a:ℂ) * hunit - c * sqA
  rw [src,dst,hc,hd,transport_scale,←mul_transport,←mul_assoc,mul_inv_cancel,one_mul,
    scale_scale,hphase]

theorem chain_eigen (es : List Wedge) (v w : Spinor) (h : Chain v w es) :
    transport (hol es) v =
      scale ((es.map phase).prod * ((es.map dilation).prod : ℂ)) w := by
  induction es generalizing v with
  | nil =>
    change v = w at h
    subst v
    apply Prod.ext <;> simp [hol,transport,scale]
  | cons e es ih =>
    obtain ⟨hv,hv',ht⟩ := h
    rw [←hv']
    change transport ((e.X⁻¹ * e.Y) * hol es) (src e) = _
    rw [mul_transport,step_eigen e hv,transport_scale,ih _ ht,scale_scale]
    simp only [List.map_cons,List.prod_cons,ofReal_mul]
    congr 1
    ring

theorem loop_eigen_phase (es : List Wedge) (v : Spinor) (h : Chain v v es) :
    transport (hol es) v =
      scale ((es.map phase).prod * ((es.map dilation).prod : ℂ)) v :=
  chain_eigen es v v h

theorem chain_modulus (es : List Wedge) (v w : Spinor) (h : Chain v w es) :
    0 < (es.map dilation).prod ∧ normSq (es.map phase).prod = 1 := by
  induction es generalizing v with
  | nil => simp
  | cons e es ih =>
    obtain ⟨he,_,ht⟩ := h
    obtain ⟨hpos,hunit⟩ := ih _ ht
    have hp : 0 < dilation e := div_pos
      (Real.sqrt_pos.mpr (sizeSq_pos (transport_ne_zero _ he.1)))
      (Real.sqrt_pos.mpr (sizeSq_pos (transport_ne_zero _ he.1)))
    have hu : normSq (phase e) = 1 := (angular_normSq ..).trans he.2.2.2
    simp only [List.map_cons,List.prod_cons,normSq_mul,hu,hunit,mul_one]
    exact ⟨mul_pos hp hpos,trivial⟩

theorem chain_sign (es : List Wedge) (v : Spinor) (h : Chain v v es)
    (realEigen : ∀ c : ℂ, transport (hol es) v = scale c v → conj c = c) :
    (es.map phase).prod = 1 ∨ (es.map phase).prod = -1 := by
  obtain ⟨hr,hu⟩ := chain_modulus es v v h
  have hr' : ((es.map dilation).prod : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have H := realEigen _ (loop_eigen_phase es v h)
  rw [map_mul,conj_ofReal] at H
  have hR := mul_right_cancel₀ hr' H
  have hs : (es.map phase).prod^2 = 1 := by
    rw [sq]
    calc
      _ = conj (es.map phase).prod * (es.map phase).prod := by rw [hR]
      _ = 1 := by rw [←normSq_eq_conj_mul_self,hu,ofReal_one]
  exact sq_eq_one_iff.mp hs

open HanGeometry

theorem tangent_plane_sign (es : List Wedge) (v : Spinor) (h : Chain v v es)
    (P Q : Mat) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hGP : (hol es).val * P * (hol es).valᴴ = P)
    (hGQ : (hol es).val * Q * (hol es).valᴴ = Q)
    (hspan : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ((a:ℂ) • P + (b:ℂ) • Q).det ≠ 0) :
    (es.map phase).prod = 1 ∨ (es.map phase).prod = -1 := by
  cases es with
  | nil => simp
  | cons e es =>
    have h' : Valid e ∧ src e = v ∧ Chain (dst e) v es := h
    have hv : v ≠ (0,0) := by
      intro hz
      have hh : sizeSq v = 1 := by rw [←h'.2.1];exact h'.1.2.1
      simp [hz,sizeSq] at hh
    exact chain_sign _ v h (fun c hc =>
      loop_eigen_real _ v c P Q hP hQ hGP hGQ hspan hv hc)

theorem sign_germ {X : Type*} [TopologicalSpace X] {x : X}
    {f : X → ℂ} (hf : ContinuousAt f x)
    (hs : ∀ᶠ y in 𝓝 x, f y = 1 ∨ f y = -1) :
    f =ᶠ[𝓝 x] fun _ => f x := by
  rcases hs.self_of_nhds with h0|h0
  · have hn : f x ≠ -1 := by rw [h0];norm_num
    filter_upwards [hs,hf.eventually_ne hn] with y hy neq
    exact (hy.resolve_right neq).trans h0.symm
  · have hn : f x ≠ 1 := by rw [h0];norm_num
    filter_upwards [hs,hf.eventually_ne hn] with y hy neq
    exact (hy.resolve_left neq).trans h0.symm

/-- Geometric gluing for one oriented cycle, including both tetrad edge
vectors. The angular factor and its derivative are *outputs*. -/
def ClosedPlane (es : List Wedge) : Prop :=
  ∃ (v : Spinor) (P Q : Mat), Chain v v es ∧ Pᴴ = P ∧ Qᴴ = Q ∧
    (hol es).val * P * (hol es).valᴴ = P ∧ (hol es).val * Q * (hol es).valᴴ = Q ∧
    ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ((a:ℂ) • P + (b:ℂ) • Q).det ≠ 0

lemma closed_sign {es : List Wedge} (h : ClosedPlane es) :
    (es.map phase).prod = 1 ∨ (es.map phase).prod = -1 := by
  obtain ⟨v,P,Q,hv,hP,hQ,hGP,hGQ,hspan⟩ := h
  exact tangent_plane_sign es v hv P Q hP hQ hGP hGQ hspan

lemma chain_valid {es : List Wedge} {v w : Spinor} (h : Chain v w es) :
    ∀ e ∈ es, Valid e := by
  induction es generalizing v with
  | nil => simp
  | cons e es ih =>
    change Valid e ∧ src e = v ∧ Chain (dst e) w es at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact h.1
    · exact ih h.2.2 x htail

lemma product_deriv {ι : Type*} (es : List ι) (A : ι → ℝ → ℂ) (d : ι → ℂ)
    (hd : ∀ i ∈ es, HasDerivAt (A i) (d i) 0) (hn : ∀ i ∈ es, A i 0 ≠ 0) :
    HasDerivAt (fun t => (es.map fun i => A i t).prod)
      ((es.map (fun i => d i / A i 0)).sum * (es.map fun i => A i 0).prod) 0 := by
  induction es with
  | nil => simpa using (hasDerivAt_const (0:ℝ) (1:ℂ))
  | cons i es ih =>
    have h := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))
    have hi := hd i (by simp)
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    apply (hi.fun_mul h).congr_deriv
    have hn' := hn i (by simp)
    field_simp

/-- Differentiate the closed eigenphase without imposing any principal
logarithm on individual rays; even a negative lift is harmless. -/
theorem loop_log_deriv {ι : Type*} (es : List ι) (W : ι → ℝ → Wedge) (d : ι → ℂ)
    (hd : ∀ i ∈ es, HasDerivAt (fun t => phase (W i t)) (d i) 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), ClosedPlane (es.map fun i => W i t)) :
    (es.map (fun i => d i / phase (W i 0))).sum = 0 := by
  let F : ℝ → ℂ := fun t => (es.map (fun i => phase (W i t))).prod
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), F t = 1 ∨ F t = -1 := by
    filter_upwards [hg] with t ht
    simpa only [List.map_map,Function.comp_def,F] using closed_sign ht
  have hn : ∀ i ∈ es, phase (W i 0) ≠ 0 := by
    obtain ⟨v,P,Q,h,_⟩ := hg.self_of_nhds
    intro i hi
    have he := chain_valid h (W i 0) (List.mem_map_of_mem hi)
    have hu : normSq (phase (W i 0)) = 1 := (angular_normSq ..).trans he.2.2.2
    intro hz
    simp [hz] at hu
  have hp := product_deriv es (fun i t => phase (W i t)) d hd hn
  have hc : ContinuousAt F 0 := hp.continuousAt
  have he : HasDerivAt F 0 0 :=
    (hasDerivAt_const (0:ℝ) (F 0)).congr_of_eventuallyEq (sign_germ hc hs)
  have hne : F 0 ≠ 0 := by
    rcases hs.self_of_nhds with h | h <;> rw [h] <;> norm_num
  exact (mul_eq_zero.mp (hp.unique he)).resolve_right hne

#print axioms loop_log_deriv

#print axioms loop_eigen_phase
#print axioms tangent_plane_sign
#print axioms sign_germ
end
end LQG.SpinFoam.HanSpinor

/- Cycle -/
/-!
# Exact phase potentials on the forty native hinge cycles

Each wedge points from its incoming to its outgoing physical key.
The oriented walk to a fixed origin recovers a potential by finite
summation. The kernel checks the concrete combinatorial identity at
every occurrence. No abstract simply connectedness assumption is used.
-/
namespace LQG.SpinFoam.SharedPhase.Cell
noncomputable section

/-- Follow outgoing edges until reaching the source of the first edge.
The length of the list suffices for a simple cycle. -/
private def toRoot (es : List Occ) : ℕ → PhaseKey → List Occ
  | 0, _ => []
  | n+1, k =>
    if k = src (es.headD (0,0)) then [] else
    match es.find? (fun e => src e == k) with
    | none => []
    | some e => e :: toRoot es n (dst e)

private def pathToRoot (r : Fin 40) := toRoot (visits r) (visits r).length

/- Along each edge the two paths differ by that edge, modulo one
full circuit at the origin. This is stronger than balance of incidence. -/
set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem path_certificate : ∀ r : Fin 40, ∀ e ∈ visits r,
    e :: pathToRoot r (dst e) = pathToRoot r (src e) ∨
    (e :: pathToRoot r (dst e)).Perm (visits r) ∧ pathToRoot r (src e) = [] := by
  decide +kernel

private theorem potential_sum (R : Occ → ℂ) (p : PhaseKey → ℂ)
    (es : List Occ) (h : ∀ e ∈ es, R e = p (src e) - p (dst e)) :
    (es.map R).sum = ((es.map src).map p).sum - ((es.map dst).map p).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, he, ht]
    ring

def phasePotential (r : Fin 40) (R : Occ → ℂ) (k : PhaseKey) : ℂ :=
  ((pathToRoot r k).map R).sum

theorem phasePotential_edge (r : Fin 40) (R : Occ → ℂ)
    (hz : ((visits r).map R).sum = 0) (e : Occ) (he : e ∈ visits r) :
    R e = phasePotential r R (src e) - phasePotential r R (dst e) := by
  apply eq_sub_iff_add_eq.mpr
  change ((e :: pathToRoot r (dst e)).map R).sum = ((pathToRoot r (src e)).map R).sum
  rcases path_certificate r e he with h | ⟨h,hroot⟩
  · rw [h]
  · rw [(h.map R).sum_eq, hz, hroot]
    simp

theorem phase_potential_iff (r : Fin 40) (R : Occ → ℂ) :
    (∃ p : PhaseKey → ℂ, ∀ e ∈ visits r, R e = p (src e) - p (dst e)) ↔
    ((visits r).map R).sum = 0 := by
  constructor
  · rintro ⟨p,h⟩
    rw [potential_sum R p _ h, ((native_pairing r).map p).sum_eq, sub_self]
  · intro h
    exact ⟨phasePotential r R, phasePotential_edge r R h⟩

/-- Normalized exponential lift, allowing the complex-linear Bloch
extension. For imaginary rates the lift is a genuine unit phase. -/
def phaseLift (p : PhaseKey → ℂ) (k : PhaseKey) (t : ℝ) : ℂ :=
  Complex.exp ((t:ℂ) * (p k / 2))

theorem phaseLift_jet (p : PhaseKey → ℂ) (k : PhaseKey) :
    HasDerivAt (phaseLift p k) (p k / 2) 0 := by
  unfold phaseLift
  simpa using!
    (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (p k / 2)).cexp)

theorem phaseLift_unit (p : PhaseKey → ℂ) (k : PhaseKey) (hp : (p k).re = 0)
    (t : ℝ) : ‖phaseLift p k t‖ = 1 := by
  rw [phaseLift, Complex.norm_exp]
  simp [Complex.mul_re, hp]

theorem phase_jet_of_sum_zero (r : Fin 40) (R : Occ → ℂ)
    (hz : ((visits r).map R).sum = 0) :
    ∃ (u : PhaseKey → ℝ → ℂ) (du : PhaseKey → ℂ),
      (∀ k, HasDerivAt (u k) (du k) 0) ∧ (∀ k, u k 0 = 1) ∧
        ∀ e ∈ visits r, R e = 2 * du (src e) - 2 * du (dst e) := by
  refine ⟨phaseLift (phasePotential r R), fun k => phasePotential r R k / 2,
    phaseLift_jet _, fun k => by simp [phaseLift], ?_⟩
  intro e he
  rw [phasePotential_edge r R hz e he]
  ring

#print axioms phase_potential_iff
#print axioms phase_jet_of_sum_zero
end
end LQG.SpinFoam.SharedPhase.Cell

/- Order -/
/-! An explicit cyclic order of the original 24-flag incidence list. -/
namespace LQG.SpinFoam.SharedPhase.Cell

/-- The source of the first occurrence in the physical enumeration.
The default on an empty list is never used on the forty native faces. -/
def origin (r : Fin 40) : PhaseKey := src ((visits r).headD (0,0))

private def takeSteps (es : List Occ) : ℕ → PhaseKey → List Occ
  | 0, _ => []
  | n+1, k =>
    match es.find? (fun e => src e == k) with
    | none => []
    | some e => e :: takeSteps es n (dst e)

/-- Starting at a genuine occurrence, follow the oriented endpoint
for exactly as many steps as there are visits. -/
def walk (r : Fin 40) : List Occ := takeSteps (visits r) (visits r).length (origin r)

def Follows : PhaseKey → List Occ → PhaseKey → Prop
  | s, [], z => s = z
  | s, e :: es, z => src e = s ∧ Follows (dst e) es z

@[simp] theorem follows_nil (s z : PhaseKey) :
    Follows s [] z ↔ s = z := Iff.rfl

@[simp] theorem follows_cons (s z : PhaseKey) (e : Occ) (es : List Occ) :
    Follows s (e :: es) z ↔ src e = s ∧ Follows (dst e) es z := Iff.rfl

private def checkLinks : PhaseKey → List Occ → PhaseKey → Bool
  | s, [], z => decide (s = z)
  | s, e :: es, z => decide (src e = s) && checkLinks (dst e) es z

private theorem links_sound (s z : PhaseKey) (es : List Occ) :
    checkLinks s es z = true ↔ Follows s es z := by
  induction es generalizing s with
  | nil => simp [checkLinks]
  | cons e es ih => simp [checkLinks, ih]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem native_walk_certificate : ∀ r : Fin 40,
    (walk r).Perm (visits r) ∧
    checkLinks (origin r) (walk r) (origin r) = true ∧
    ((walk r).length = 4 ∨ (walk r).length = 6) ∧
    ((walk r).map src).Nodup := by
  decide +kernel

theorem walk_perm (r : Fin 40) : (walk r).Perm (visits r) :=
  (native_walk_certificate r).1

theorem walk_closed (r : Fin 40) : Follows (origin r) (walk r) (origin r) :=
  (links_sound _ _ _).mp (native_walk_certificate r).2.1

theorem walk_length (r : Fin 40) : (walk r).length = 4 ∨ (walk r).length = 6 :=
  (native_walk_certificate r).2.2.1

theorem walk_nonempty (r : Fin 40) : walk r ≠ [] := by
  intro h
  have H := walk_length r
  simp [h] at H

theorem walk_simple (r : Fin 40) : ((walk r).map src).Nodup :=
  (native_walk_certificate r).2.2.2

theorem walk_sum (r : Fin 40) (F : Occ → ℂ) :
    ((walk r).map F).sum = ((visits r).map F).sum :=
  ((walk_perm r).map F).sum_eq

#print axioms walk_perm
#print axioms walk_closed
#print axioms walk_length
#print axioms walk_simple
#print axioms walk_sum
end LQG.SpinFoam.SharedPhase.Cell

/- Hinge -/
/-! Han Appendix G, from local edge transport to a phase potential on
the forty oriented cycles. -/
namespace LQG.SpinFoam.HanHinge
open SharedPhase.Cell HanGeometry Matrix Complex Filter
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def edgeImage (G : Frame) (P : Mat) : Mat := G.val * P * G.valᴴ

theorem compose (G F : Frame) (P : Mat) :
    edgeImage (G * F) P = edgeImage G (edgeImage F P) := by
  simp only [edgeImage, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem one_image (P : Mat) : edgeImage 1 P = P := by simp [edgeImage]

def Match (w : HanSpinor.Wedge) (p q : Mat) : Prop :=
  edgeImage w.X p = edgeImage w.Y q

theorem pullback {w : HanSpinor.Wedge} {p q : Mat} (h : Match w p q) :
    edgeImage (w.X⁻¹*w.Y) q = p := by
  unfold Match at h
  rw [compose, ← h, ← compose, inv_mul_cancel, one_image]

theorem transport_path (W : Occ → HanSpinor.Wedge) (P : PhaseKey → Mat)
    {s z : PhaseKey} {l : List Occ} (hl : Follows s l z)
    (hm : ∀ e ∈ l, Match (W e) (P (src e)) (P (dst e))) :
    edgeImage (HanSpinor.hol (l.map W)) (P z) = P s := by
  induction l generalizing s with
  | nil =>
    have h : s = z := hl
    subst s
    simpa [HanSpinor.hol] using one_image (P z)
  | cons e l ih =>
    obtain ⟨h1,h2⟩ := (follows_cons s z e l).mp hl
    have ht := ih h2 (fun i hi => hm i (List.mem_cons_of_mem _ hi))
    have he := pullback (hm e (by simp))
    have prod : HanSpinor.hol ((e::l).map W) =
        ((W e).X⁻¹*(W e).Y) * HanSpinor.hol (l.map W) := by
      simp only [HanSpinor.hol,List.map_cons,List.prod_cons]
    rw [prod,compose,ht,he,h1]

theorem spin_path (W : Occ → HanSpinor.Wedge) (ξ : PhaseKey → Spinor)
    {s z : PhaseKey} {l : List Occ} (hl : Follows s l z)
    (he : ∀ i ∈ l, HanSpinor.Valid (W i) ∧
      HanSpinor.src (W i) = ξ (src i) ∧ HanSpinor.dst (W i) = ξ (dst i)) :
    HanSpinor.Chain (ξ s) (ξ z) (l.map W) := by
  induction l generalizing s with
  | nil =>
    have h : s = z := hl
    exact congrArg ξ h
  | cons e l ih =>
    obtain ⟨h1,h2⟩ := (follows_cons s z e l).mp hl
    obtain ⟨hv,hx,hy⟩ := he e (by simp)
    rw [List.map_cons,HanSpinor.Chain,hy]
    exact ⟨hv,hx.trans (congrArg ξ h1),ih h2 (fun i hi => he i (List.mem_cons_of_mem _ hi))⟩

def development (r : Fin 40) (W : Occ → HanSpinor.Wedge)
    (P Q : PhaseKey → Mat) (ξ : PhaseKey → Spinor) : Prop :=
  (P (origin r))ᴴ = P (origin r) ∧ (Q (origin r))ᴴ = Q (origin r) ∧
  (∀ e ∈ visits r, HanSpinor.Valid (W e) ∧
    HanSpinor.src (W e) = ξ (src e) ∧ HanSpinor.dst (W e) = ξ (dst e)) ∧
  (∀ e ∈ visits r, Match (W e) (P (src e)) (P (dst e))) ∧
  (∀ e ∈ visits r, Match (W e) (Q (src e)) (Q (dst e)))

theorem closed_plane (r : Fin 40) (W : Occ → HanSpinor.Wedge)
    (P Q : PhaseKey → Mat) (ξ : PhaseKey → Spinor) (h : development r W P Q ξ)
    (hspan : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      ((a:ℂ) • P (origin r) + (b:ℂ) • Q (origin r)).det ≠ 0) :
    HanSpinor.ClosedPlane ((walk r).map W) := by
  have rel (i : Occ) (hi : i ∈ walk r) := (walk_perm r).mem_iff.mp hi
  obtain ⟨hp,hq,hv,hm,hn⟩ := h
  exact ⟨ξ (origin r),P (origin r),Q (origin r),
    spin_path W ξ (walk_closed r) (fun i hi => hv i (rel i hi)),
    hp,hq,transport_path W P (walk_closed r) (fun i hi => hm i (rel i hi)),
    transport_path W Q (walk_closed r) (fun i hi => hn i (rel i hi)),hspan⟩

theorem loop_zero (r : Fin 40) (W : Occ → ℝ → HanSpinor.Wedge) (d : Occ → ℂ)
    (hd : ∀ i ∈ visits r, HasDerivAt (fun t => HanSpinor.phase (W i t)) (d i) 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), ∃ P Q ξ, development r (fun i => W i t) P Q ξ ∧
      0 < sizeEdge (P (origin r)) ∧ 0 < discEdge (P (origin r)) (Q (origin r))) :
    ((visits r).map (fun i => d i / HanSpinor.phase (W i 0))).sum = 0 := by
  rw [← walk_sum]
  apply HanSpinor.loop_log_deriv (walk r) W d
    (fun i hi => hd i ((walk_perm r).mem_iff.mp hi))
  filter_upwards [hg] with t ht
  obtain ⟨P,Q,ξ,hv,hp,hq⟩ := ht
  exact closed_plane r _ P Q ξ hv (plane_invertible _ _ hp hq)

#print axioms transport_path
#print axioms closed_plane
#print axioms loop_zero
end
end LQG.SpinFoam.HanHinge

/- Apply -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse
open scoped Matrix BigOperators
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

/-- The lightweight cell and the action use the same ten triangle slots
on each of the same 24 flags. Only the tables are compared here. -/
private theorem phase_key_alignment :
    ∀ f : Fin 24, ∀ i : Fin 10, ∀ b : Bool,
      LQG.SpinFoam.SharedPhase.Cell.phaseKey f i b = phaseKey f i b := by
  decide +kernel

open LQG.SpinFoam.SharedPhase

theorem physical_visit_iff (r : Fin 40) (f : Fin 24) (i : Fin 10) :
    (f,i) ∈ Cell.visits r ↔ globalSlot f (.inl i) = .inr (.inl r) := by
  rw [actual_row_slot, Cell.visits, List.mem_flatMap]
  have e : Cell.triType (Cell.triInc f i) = realRow r ↔
      triType (triInc f i) = realRow r := Iff.rfl
  constructor
  · rintro ⟨a,_,h⟩
    obtain ⟨b,_,hb⟩ := List.mem_filterMap.mp h
    split at hb
    · rename_i hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hh
    · contradiction
  · intro h
    refine ⟨f,by simp,List.mem_filterMap.mpr ⟨i,by simp,?_⟩⟩
    have hh : Cell.triType (Cell.triInc f i) = Cell.realRow r := e.mpr h
    exact if_pos hh

/-- The defect is the actual Schur row in hinge coordinates minus the
oriented geometric boost row. No phase or local agreement is assumed. -/
def physicalRowDefect (g : ℝ) (Q : Fin 24 → LocalQ) (q : Torus)
    (x : Rods) (r : Fin 40) (e : Cell.Occ) : ℂ :=
  (Q e.1 *ᵥ nativeLocalMetric concreteNativeShape e.1 (opticalLocalRods q x e.1)) (.inl e.2) /
    basePhase q (triBase (triInc e.1 e.2)) -
    nativeCost g r * localCoeff q x e.1 e.2

/-- The exact single-cycle obstruction in the native, complexified
LocalAgreement definition. The derivative factor 2 comes from 2j. -/
theorem localAgreement_iff_defect_sum_zero (g : ℝ) (Q : Fin 24 → LocalQ) :
    LocalAgreement g Q ↔
      ∀ (q : Torus) (x : Rods) (r : Fin 40),
        ((Cell.visits r).map (physicalRowDefect g Q q x r)).sum = 0 := by
  constructor
  · intro h q x r
    obtain ⟨u,du,hu,hu0,hl⟩ := h q x r
    apply (Cell.phase_potential_iff r _).mp
    refine ⟨fun k => 2 * du k, ?_⟩
    rintro ⟨f,i⟩ he
    have hi := (physical_visit_iff r f i).mp he
    have hjet := twistLog_jet (localLogJet_deriv g q x r f i hi)
      (hu (phaseKey f i true)) (hu (phaseKey f i false))
      (hu0 _) (hu0 _)
    have eq := (hl f i hi).unique hjet
    simp only [physicalRowDefect, Cell.src, Cell.dst, phase_key_alignment]
    rw [eq]
    ring
  · intro h q x r
    obtain ⟨u,du,hu,hu0,he⟩ := Cell.phase_jet_of_sum_zero r _ (h q x r)
    refine ⟨u,du,hu,hu0,?_⟩
    intro f i hi
    have eq := he (f,i) ((physical_visit_iff r f i).mpr hi)
    simp only [physicalRowDefect, Cell.src, Cell.dst, phase_key_alignment] at eq
    apply (twistLog_jet (localLogJet_deriv g q x r f i hi)
      (hu (phaseKey f i true)) (hu (phaseKey f i false))
      (hu0 _) (hu0 _)).congr_deriv
    rw [← eq]
    ring

#print axioms localAgreement_iff_defect_sum_zero
end
end LQG.Continuum.EPRLNativeSewnIncidence

/- RowSum -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse LQG.SpinFoam.SharedPhase Finset Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

private theorem sum_flatMap_han {A B:Type*}(F:B→ℂ)(xs:List A)(G:A→List B):
    ((xs.flatMap G).map F).sum=(xs.map fun a=>((G a).map F).sum).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=> simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem sum_filterMap_han {A B:Type*}(F:B→ℂ)(xs:List A)(G:A→Option B):
    ((xs.filterMap G).map F).sum=(xs.map fun a=>match G a with | none=>0 | some b=>F b).sum:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=> cases h:G a <;> simp [List.filterMap_cons,h,ih]

private theorem sum_finRange_han {n:Nat}(F:Fin n→ℂ):
    ((List.finRange n).map F).sum=∑ i:Fin n,F i:=by
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem sum_physical_visits (r : Fin 40) (F : Cell.Occ → ℂ) :
    ((Cell.visits r).map F).sum =
      ∑ f : Fin 24, ∑ i : Fin 10,
        if globalSlot f (.inl i) = .inr (.inl r) then F (f,i) else 0 := by
  rw [Cell.visits,sum_flatMap_han,sum_finRange_han]
  apply Finset.sum_congr rfl
  intro f _
  rw [sum_filterMap_han,sum_finRange_han]
  apply Finset.sum_congr rfl
  intro i _
  have hh : globalSlot f (.inl i) = .inr (.inl r) ↔
      Cell.triType (Cell.triInc f i) = Cell.realRow r := actual_row_slot r f i
  by_cases h : globalSlot f (.inl i) = .inr (.inl r)
  · rw [if_pos h,if_pos (hh.mp h)]
  · rw [if_neg h,if_neg (mt hh.mpr h)]

theorem defect_sum_is_sewn_discrepancy (g : ℝ) (Q:Fin 24 → LocalQ)
    (q : Torus) (x : Rods) (r : Fin 40) :
    ((Cell.visits r).map (physicalRowDefect g Q q x r)).sum =
    (sewnHessian q Q *ᵥ nativePhysicalMetric q 0 x) (.inr (.inl r)) -
      (Complex.I * (g:ℂ)) * actualAreaDeficit q x r := by
  have hLocal (f : Fin 24) : pullback q f *ᵥ nativePhysicalMetric q 0 x =
      nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f) :=
    actual_optical_forward_pullback q x f
  let B := fun (f : Fin 24) (i : Fin 10) =>
    (Q f *ᵥ nativeLocalMetric concreteNativeShape f (opticalLocalRods q x f)) (.inl i) /
      basePhase q (triBase (triInc f i))
  have he (f : Fin 24) (i : Fin 10) :
      (if globalSlot f (.inl i) = .inr (.inl r) then physicalRowDefect g Q q x r (f,i) else 0) =
      (if globalSlot f (.inl i) = .inr (.inl r) then B f i else 0) -
      nativeCost g r * (if globalSlot f (.inl i) = .inr (.inl r) then localCoeff q x f i else 0) := by
    by_cases h : globalSlot f (.inl i) = .inr (.inl r)
    · simp only [if_pos h]; rfl
    · simp [h]
  have hS : (sewnHessian q Q *ᵥ nativePhysicalMetric q 0 x) (.inr (.inl r)) =
      ∑ f:Fin 24, ∑ i:Fin 10, if globalSlot f (.inl i) = .inr (.inl r) then B f i else 0 := by
    rw [actual_sewn_row]
    simp_rw [hLocal,Fintype.sum_sum_type]
    simp only [globalSlot,Sum.inr.injEq,Sum.inr_ne_inl,ite_false,sum_const_zero,add_zero]
    rfl
  rw [sum_physical_visits,hS]
  simp_rw [he,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold localCoeff
  rw [actual_optical_geometric_rows]
  unfold actualAreaDeficit nativeCost
  ring

theorem localAgreement_iff_sewn_spin (g : ℝ) (Q : Fin 24 → LocalQ) :
    LocalAgreement g Q ↔
    ∀ q x (r : Fin 40), (sewnHessian q Q *ᵥ nativePhysicalMetric q 0 x) (.inr (.inl r)) =
      (Complex.I * (g:ℂ)) * actualAreaDeficit q x r := by
  rw [localAgreement_iff_defect_sum_zero]
  simp only [defect_sum_is_sewn_discrepancy, sub_eq_zero]

#print axioms defect_sum_is_sewn_discrepancy
#print axioms localAgreement_iff_sewn_spin
end
end LQG.Continuum.EPRLNativeSewnIncidence

/- Schur -/
namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeSchurLossAlgebra
open LQG.Continuum.EPRLNativeFixedAreaInverse
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLGeometricSpinGradient
open Complex Matrix Finset Module Filter
open scoped BigOperators Topology Matrix
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false


/-- A pure area displacement leaves every normalized spinor, group and ray
    coordinate unchanged, at arbitrary displacement of the other slots. -/
theorem localEnds_spin_shift (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (e : Face) (x : FullLocalDomain) (i : Fin 10) (s : ℝ) :
    localEnds S B e (x + s • bDirection (.inl i)) = localEnds S B e x := by
  have tc (a : Tet) :
      tetraCoordinates (x + s • bDirection (.inl i)).1 a =
      tetraCoordinates x.1 a := by
    funext k
    simp [tetraCoordinates, bDirection, boundaryBasis]
  unfold localEnds
  rw [tc,tc]
  have h2 : (x + s • bDirection (.inl i)).2 = x.2 := by simp [bDirection]
  rw [h2]

/-- Spin variation is exactly affine with the original reference denominator
    fixed. No neighbourhood-wise stationarity of the varied data is needed. -/
theorem physical_spin_shift (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (f : Flag) (gamma : ℝ) (x : FullLocalDomain) (i : Fin 10) (s : ℝ) :
    physicalLocalAction S B f gamma (x + s • bDirection (.inl i)) =
    physicalLocalAction S B f gamma x +
      s • ((2:ℝ) • Complex.log (actualKernel gamma (localEnds S B (triangleFace i) x) /
        referenceKernel S gamma (triangleFace i))) := by
  classical
  let c := (2:ℝ) • Complex.log (actualKernel gamma (localEnds S B (triangleFace i) x) /
        referenceKernel S gamma (triangleFace i))
  have si : faceSlot (triangleFace i) = i :=
    (Equiv.ofBijective triangleFace triangleFace_bijective).symm_apply_apply i
  have eq (e : Face) : physicalLocalWedge S B f gamma e (x + s • bDirection (.inl i)) =
      physicalLocalWedge S B f gamma e x + (if e = triangleFace i then s • c else 0) := by
    unfold physicalLocalWedge
    rw [localEnds_spin_shift]
    by_cases h : e = triangleFace i
    · subst e
      rw [ite_eq_left rfl]
      have js : localSpin f (triangleFace i) (x + s • bDirection (.inl i)).1 =
          localSpin f (triangleFace i) x.1 + s := by
        simp [localSpin,si,bDirection,boundaryBasis,add_assoc]
      rw [js]
      unfold fixedReferenceLog
      dsimp only [c]
      rw [mul_add,add_smul,smul_smul,mul_comm s]
    · rw [ite_eq_right h,add_zero]
      have hi : faceSlot e ≠ i := fun he => h (faceSlot.injective (he.trans si.symm))
      have js : localSpin f e (x + s • bDirection (.inl i)).1 = localSpin f e x.1 := by
        simp [localSpin,bDirection,boundaryBasis,hi]
      rw [js]
  unfold physicalLocalAction
  simp_rw [eq]
  rw [Finset.sum_add_distrib]
  simp [c]

theorem physical_spin_slope (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (f : Flag) (gamma : ℝ) (x : FullLocalDomain) (i : Fin 10) :
    deriv (fun s : ℝ => physicalLocalAction S B f gamma (x + s • bDirection (.inl i))) 0 =
    (2:ℝ) • Complex.log (actualKernel gamma (localEnds S B (triangleFace i) x) /
        referenceKernel S gamma (triangleFace i)) := by
  simp_rw [physical_spin_shift]
  exact (translate_derivative _ _).deriv

/-- The real angular rate is taken on the very same ends as the boost.
No choice of a new angular lift enters. -/
def localBoostRate (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (i : Fin 10) (v : FullLocalDomain) : ℝ :=
  deriv (fun t : ℝ => let D := localEnds S B (triangleFace i) (t • v); phaseAngle D.1.1 D.1.2) 0

def localAngularRate (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (i : Fin 10) (v : FullLocalDomain) : ℂ :=
  let D := fun t : ℝ => localEnds S B (triangleFace i) (t • v)
  2 * deriv (fun t => orientedAngular (D t)) 0 / orientedAngular (D 0)

/-- The original action gives the boost term and a genuine angular logarithmic
derivative even for a direction not known to be geometric. -/
theorem physical_spin_split (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (f : Flag) (γ : ℝ) (one : ∀ e, S.D.twoSpin e = 1)
    (v : FullLocalDomain) (i : Fin 10) :
    fullH S B f γ v (bDirection (.inl i)) =
      ((γ * localBoostRate S B i v : ℝ) : ℂ) * I + localAngularRate S B i v := by
  let e := triangleFace i
  let D := fun t : ℝ => localEnds S B e (t • v)
  have h0 : D 0 = (S.ends e 0,(S.D.front e,S.D.back e)) := by
    dsimp only [D]; rw [zero_smul,localEnds_zero]
  have facts := (S.atlas e).center_facts 0 0 0
  have ha : (D 0).1.1 ≠ (0,0) := by rw [h0,S.base]; exact facts.1
  have hb : (D 0).1.2 ≠ (0,0) := by rw [h0,S.base]; exact facts.2.1
  have hd : DifferentiableAt ℝ D 0 := by
    have h : DifferentiableAt ℝ (localEnds S B e) ((0:ℝ) • v) := by
      rw [zero_smul]
      exact (localEnds_smooth S B e).differentiableAt (by norm_num)
    exact h.comp 0 (line_derivative v 0).differentiableAt
  have hu : DifferentiableAt ℝ (fun t => sizeSq (D t).1.1) 0 :=
    (size_smooth.differentiable (by norm_num) _).comp 0 hd.fst.fst
  have hv : DifferentiableAt ℝ (fun t => sizeSq (D t).1.2) 0 :=
    (size_smooth.differentiable (by norm_num) _).comp 0 hd.fst.snd
  have hp : DifferentiableAt ℝ (fun t => phaseAngle (D t).1.1 (D t).1.2) 0 :=
    (hv.div hu (sizeSq_pos ha).ne').log (div_pos (sizeSq_pos hb) (sizeSq_pos ha)).ne'
  have ang (x : EndData) : actualKernel 0 x = orientedAngular x := by
    simp [actualKernel,coherentKernel,orientedAngular]
  have hA : DifferentiableAt ℝ (fun t => orientedAngular (D t)) 0 := by
    simp_rw [← ang]
    exact ((actualKernel_smooth 0 _ ha hb).differentiableAt (by norm_num)).comp 0 hd
  have hn : orientedAngular (D 0) ≠ 0 := by
    have hh : ‖orientedAngular (D 0)‖ = 1 := by
      rw [← ang,h0]
      exact referenceKernel_unit S 0 e one
    intro he
    rw [he,norm_zero] at hh
    exact zero_ne_one hh
  have h := actual_fixed_spin_gradient_split γ D (fun _ => 0)
    hp.hasDerivAt hA.hasDerivAt hn
  have hj : HasDerivAt
      (fun t : ℝ => (2:ℝ) • Complex.log (actualKernel γ (D t) / referenceKernel S γ e))
      (((γ * localBoostRate S B i v : ℝ) : ℂ) * I + localAngularRate S B i v) 0 := by
    have hr : actualKernel γ (D 0) = referenceKernel S γ e := by rw [h0]; rfl
    simp_rw [arbitrary_fixed_spin_slope,hr] at h
    simpa only [Complex.real_smul,Complex.ofReal_ofNat, localAngularRate, localBoostRate, D, e] using! h
  have component (L : ℂ →L[ℝ] ℝ) :
      L (fullH S B f γ v (bDirection (.inl i))) =
        L (((γ * localBoostRate S B i v : ℝ) : ℂ) * I + localAngularRate S B i v) := by
    have hh := component_mixed (physicalLocalAction_smooth S B f γ one) v (bDirection (.inl i)) L
    simp_rw [physical_spin_slope] at hh
    exact hh.symm.trans (L.hasFDerivAt.comp_hasDerivAt 0 hj).deriv
  exact Complex.ext (component Complex.reCLM) (component Complex.imCLM)

def schurTangent (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (f : Flag) (γ : ℝ) (b : LocalVector) : Fin 44 ⊕ LocalSlot → ℂ :=
  lift (fullHuu S B f γ) (fullHub S B f γ) b

def chartRate (S : CriticalConfiguration) (B : NativeBoundaryChart S) (γ : ℝ)
    (i : Fin 10) (x : Fin 44 ⊕ LocalSlot → ℝ) : ℂ :=
  ((γ * localBoostRate S B i (coordinateDirection x) : ℝ) : ℂ) * I +
    localAngularRate S B i (coordinateDirection x)

/-- Full complex stationary lifting by elimination. Both real rates below
are actual Fréchet mixed variations. No zero-loss hypothesis is needed. -/
theorem physical_Schur_spin_log (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (f : Flag) (hf : f ∈ nativeFlags) (γ : ℝ) (one : ∀ e, S.D.twoSpin e = 1)
    (frame : S.D.frame = nativeFrame f hf) (b : LocalVector) (i : Fin 10) :
    let z := schurTangent S B f γ b
    (physicalLocalSchur S B f γ *ᵥ b) (.inl i) =
      chartRate S B γ i (rePart z) + I * chartRate S B γ i (imPart z) := by
  let z := schurTangent S B f γ b
  dsimp only
  have hu := physical_internal_block_unit S B f hf γ one frame
  have h : (fullBlock S B f γ *ᵥ z) (.inr (.inl i)) =
      (physicalLocalSchur S B f γ *ᵥ b) (.inl i) :=
    congrFun (stationary_lift_rows (fullHuu S B f γ) (fullHub S B f γ)
      (fullHbu S B f γ) (fullHbb S B f γ) hu b) (.inr (.inl i))
  rw [← h, complex_mulVec_decomp]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,fullBlock_eval]
  change fullH S B f γ (coordinateDirection (rePart z)) (bDirection (.inl i)) +
    I * fullH S B f γ (coordinateDirection (imPart z)) (bDirection (.inl i)) = _
  rw [physical_spin_split S B f γ one,physical_spin_split S B f γ one]; rfl

/-- On a zero-loss candidate, both real and imaginary parts of the explicit
lift solve the full real and complex internal linearizations. -/
theorem zero_loss_stationary_directions
    (S : CriticalConfiguration) (B : NativeBoundaryChart S)
    (f : Flag) (hf : f ∈ nativeFlags) (γ : ℝ) (one : ∀ e, S.D.twoSpin e = 1)
    (frame : S.D.frame = nativeFrame f hf)
    (close : ∀ a k, (∑ e : Face, if e.val.1 = a then physicalArea f e.val.1 e.val.2 * boundaryAxis k (S.D.front e)
      else if e.val.2 = a then physicalArea f e.val.1 e.val.2 * boundaryAxis k (S.D.back e) else 0) = 0)
    (b : LocalVector) (h : localLoss (physicalLocalSchur S B f γ) b = 0) :
    let z := schurTangent S B f γ b
    ∀ y ∈ [rePart z, imPart z],
      (fullH S B f γ (coordinateDirection y) (coordinateDirection y)).re = 0 ∧
      ∀ p : LieDomain, fullH S B f γ (coordinateDirection y) (0,p) = 0 := by
  let z := schurTangent S B f γ b
  dsimp only
  have hn (x : Fin 44 ⊕ LocalSlot → ℝ) : 0 ≤ realLoss (fullBlock S B f γ) x := by
    rw [fullBlock_realLoss]
    exact neg_nonneg.mpr (actual_full_loss_nonpositive (hf:=hf)
      S frame close B γ one (coordinateDirection x))
  have hu := physical_internal_block_unit S B f hf γ one frame
  have hzero := (original_schur_loss_reduction (fullHuu S B f γ) (fullHub S B f γ)
    (fullHbu S B f γ) (fullHbb S B f γ) hu (actual_fullBlock_symm S B f γ one) hn b).2 h
  obtain ⟨hx,hy,ix,iy⟩ := hzero
  intro y hy'
  have key (u : Fin 44 ⊕ LocalSlot → ℝ) (hL : realLoss (fullBlock S B f γ) u = 0)
      (hi : ∀ j : Fin 44, (fullBlock S B f γ *ᵥ realVec u) (.inl j) = 0) :
      (fullH S B f γ (coordinateDirection u) (coordinateDirection u)).re = 0 ∧
      ∀ p : LieDomain, fullH S B f γ (coordinateDirection u) (0,p) = 0 := by
    rw [fullBlock_realLoss,neg_eq_zero] at hL
    exact ⟨hL,fullBlock_internal_mixed S B f γ u hi⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy'
  rcases hy' with rfl|rfl
  · exact key (rePart z) hx ix
  · exact key (imPart z) hy iy

#print axioms physical_spin_split
#print axioms physical_Schur_spin_log
#print axioms zero_loss_stationary_directions
end
end LQG.Continuum.EPRLNativeFullChart

/- Physical -/
/-! # The physical EPRL spin response on a Regge development

Use the actual complex stationary Schur lift in the common hinge frame,
split into two real tangent vectors. No assertion of phase cancellation,
source-row equality, or matrix invertibility is used in the geometric
test below. The angular contribution is the derivative of the *original*
coherent kernel, not a newly assigned phase factor.
-/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.SpinFoam.SharedPhase HanGeometry
open EPRLNativeFullChart EPRLNativeFixedAreaInverse EPRLNativeSchurLossAlgebra
open EPRLNativeWedgeDerivative EPRLNativeNodeClosure EPRLNativeVertexHessian
open EPRLNativeConcreteBoundaryChart EPRLNativeFiveGramChart
open EPRLOriginalMixedProbe EPRLGeometricSpinGradient
open Complex Filter Matrix
open scoped Topology BigOperators Matrix Matrix.Norms.Operator
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable (S : Fin 24 → CriticalConfiguration) (B : ∀ f, NativeBoundaryChart (S f))
def physicalPencil (g : ℝ) (f : Fin 24) : LocalQ :=
  physicalLocalSchur (S f) (B f) (actualFlag f) g

/-- Transport the perturbation to the same hinge origin BEFORE
taking real and imaginary parts. -/
def atHinge (q : Torus) (x : Rods) (e : Cell.Occ) : LocalVector :=
  (basePhase q (triBase (triInc e.1 e.2)))⁻¹ •
    nativeLocalMetric concreteNativeShape e.1 (opticalLocalRods q x e.1)

def velocity (g : ℝ) (q : Torus) (x : Rods) (imag : Bool) (e : Cell.Occ) : FullLocalDomain :=
  let z := schurTangent (S e.1) (B e.1) (actualFlag e.1) g (atHinge q x e)
  coordinateDirection (if imag then imPart z else rePart z)

def rawAngular (V : Cell.Occ → FullLocalDomain) (e : Cell.Occ) (t : ℝ) : ℂ :=
  orientedAngular (localEnds (S e.1) (B e.1) (triangleFace e.2) (t • V e))

def angularResponse (V : Cell.Occ → FullLocalDomain) (e : Cell.Occ) :=
  localAngularRate (S e.1) (B e.1) e.2 (V e)

def rapidity (V : Cell.Occ → FullLocalDomain) (e : Cell.Occ) :=
  localBoostRate (S e.1) (B e.1) e.2 (V e)

theorem schur_separation (g : ℝ) (q : Torus) (x : Rods) (r : Fin 40)
    (one : ∀ f e, (S f).D.twoSpin e = 1)
    (frame : ∀ f, (S f).D.frame = nativeFrame (actualFlag f) (actual_flag_mem f))
    (e : Cell.Occ) :
    let v := velocity S B g q x false
    let w := velocity S B g q x true
    physicalRowDefect g (physicalPencil S B g) q x r e =
      angularResponse S B v e + I * angularResponse S B w e +
      (I * (g:ℂ) * ((rapidity S B v e:ℂ) + I * (rapidity S B w e:ℂ)) -
        nativeCost g r * localCoeff q x e.1 e.2) := by
  have eq := physical_Schur_spin_log (S e.1) (B e.1) (actualFlag e.1)
    (actual_flag_mem e.1) g (one e.1) (frame e.1) (atHinge q x e) e.2
  have m :
      (physicalPencil S B g e.1 *ᵥ nativeLocalMetric concreteNativeShape e.1
          (opticalLocalRods q x e.1)) (.inl e.2) / basePhase q (triBase (triInc e.1 e.2)) =
      (physicalPencil S B g e.1 *ᵥ atHinge q x e) (.inl e.2) := by
    rw [atHinge,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  dsimp only [physicalRowDefect]
  rw [m,physicalPencil,eq]
  simp only [chartRate,angularResponse,rapidity,velocity,Bool.false_eq_true,ite_false,ite_true,
    Complex.ofReal_mul]
  ring


def endsOf (w : HanSpinor.Wedge) : EndData :=
  ((transport w.X w.z, transport w.Y w.z), w.ξ, w.η)

def physicalEnds (V : Cell.Occ → FullLocalDomain) (e : Cell.Occ) (t : ℝ) : EndData :=
  localEnds (S e.1) (B e.1) (triangleFace e.2) (t • V e)

/-- Compare the four spinors before applying any action or logarithm. -/
def endJet (F G : ℝ → EndData) : Prop :=
  F 0 = G 0 ∧ ∃ v, HasDerivAt F v 0 ∧ HasDerivAt G v 0

theorem endJet.read {F G : ℝ → EndData} (he : endJet F G)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : EndData → Y) (hf : DifferentiableAt ℝ f (F 0)) :
    HasDerivAt (fun t => f (G t)) (deriv (fun t => f (F t)) 0) 0 := by
  obtain ⟨e,v,hF,hG⟩ := he
  have h1 := hf.hasFDerivAt.comp_hasDerivAt 0 hF
  rw [e] at hf
  have h2 := hf.hasFDerivAt.comp_hasDerivAt 0 hG
  exact h2.congr_deriv (by change _ = deriv (f ∘ F) 0; rw [h1.deriv,e])

def ReggeMotion (r : Fin 40) (V : Cell.Occ → FullLocalDomain)
    (W : Cell.Occ → ℝ → HanSpinor.Wedge) : Prop :=
  (∀ i ∈ Cell.visits r, endJet (physicalEnds S B V i) (fun t => endsOf (W i t))) ∧
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ P Q ξ, HanHinge.development r (fun i => W i t) P Q ξ ∧
      0 < sizeEdge (P (Cell.origin r)) ∧
      0 < discEdge (P (Cell.origin r)) (Q (Cell.origin r))

set_option maxHeartbeats 5000000 in
theorem actual_angular_vanishes (r : Fin 40) (V : Cell.Occ → FullLocalDomain)
    (W : Cell.Occ → ℝ → HanSpinor.Wedge) (hw : ReggeMotion S B r V W) :
    ((Cell.visits r).map (angularResponse S B V)).sum = 0 := by
  let d := fun i => deriv (rawAngular S B V i) 0
  have eq (i : Cell.Occ) (hi : i ∈ Cell.visits r) :
      rawAngular S B V i 0 = HanSpinor.phase (W i 0) :=
    by
      change orientedAngular (physicalEnds S B V i 0) = orientedAngular (endsOf (W i 0))
      rw [(hw.1 i hi).1]
  have hd (i : Cell.Occ) (hi : i ∈ Cell.visits r) :
      HasDerivAt (fun t => HanSpinor.phase (W i t)) (d i) 0 := by
    let F := physicalEnds S B V i
    let e := triangleFace i.2
    have h0 : F 0 = ((S i.1).ends e 0, ((S i.1).D.front e,(S i.1).D.back e)) := by
      unfold F physicalEnds
      rw [zero_smul,localEnds_zero]
    have facts := ((S i.1).atlas e).center_facts 0 0 0
    have ha : (F 0).1.1 ≠ (0,0) := by rw [h0,(S i.1).base]; exact facts.1
    have hb : (F 0).1.2 ≠ (0,0) := by rw [h0,(S i.1).base]; exact facts.2.1
    have he : orientedAngular = actualKernel 0 := by
      funext x
      simp [orientedAngular,actualKernel,coherentKernel]
    change HasDerivAt (fun t => orientedAngular (endsOf (W i t)))
      (deriv (fun t => orientedAngular (physicalEnds S B V i t)) 0) 0
    refine endJet.read (hw.1 i hi) orientedAngular ?_
    rw [he]
    exact (actualKernel_smooth 0 (F 0) ha hb).differentiableAt (by norm_num)
  have hz := HanHinge.loop_zero r W d hd hw.2
  have scale (l : List Cell.Occ) (sub : ∀ i ∈ l, i ∈ Cell.visits r) :
      (l.map (angularResponse S B V)).sum =
        2 * (l.map fun i => d i / HanSpinor.phase (W i 0)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h := ih (fun k hk => sub k (List.mem_cons_of_mem _ hk))
      have hc : angularResponse S B V i = 2 * d i / rawAngular S B V i 0 := rfl
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,h,hc,eq i (sub i (by simp))]
      ring
  rw [scale (Cell.visits r) (fun _ h => h),hz,mul_zero]

#print axioms schur_separation
#print axioms actual_angular_vanishes

end
end LQG.Continuum.EPRLNativeSewnIncidence

/- Metric -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open EPRLNativeWedgeDerivative EPRLNativeNodeClosure EPRLNativeMetricDifferential
open EPRLNativeCriticalFrames EPRLNativeSignedAngleChart EPRLNativeSelectedRatio
open EPRLNativeFixedAreaInverse EPRLNativeFullChart EPRLGeometricSpinGradient
open EPRLOriginalMixedProbe EPRLBulkGeometricPencil LQG.SpinFoam.SharedPhase
open Complex Filter Matrix
open scoped Topology BigOperators Matrix Matrix.Norms.Operator
set_option maxHeartbeats 410000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- From the CP¹ stationarity equation, the actual eigenratio determines
the signed rapidity. Only the component at the base fixes its sign. -/
theorem log_from_critical (w : HanSpinor.Wedge)
    (hz : w.z ≠ (0,0)) (hc : ∀ v, tangentGap w.X w.Y w.z v = 0) :
    let r := sizeSq (transport w.Y w.z) / sizeSq (transport w.X w.z)
    Real.log r = ratioSign r * Real.arcosh (coshBetween w.X w.Y) := by
  intro r
  have ha := transport_ne_zero w.X hz
  have hr : 0 < r := div_pos (sizeSq_pos (transport_ne_zero _ hz)) (sizeSq_pos ha)
  have h := unsignedRapidity_of_eigen (w.X⁻¹*w.Y) ha hr (gradient_boost_eigen hz hc)
  change Real.arcosh (coshBetween w.X w.Y) = |Real.log r| at h
  rw [h,ratioSign]
  by_cases h1 : 1 < r
  · rw [ite_eq_left h1,one_mul,abs_of_pos (Real.log_pos h1)]
  · rw [ite_eq_right h1,neg_one_mul,abs_of_nonpos (Real.log_nonpos hr.le (le_of_not_gt h1)),neg_neg]

def nativeGramColumn (r : Fin 40) (e : Cell.Occ) (j : Fin 10) :=
  nativeSignedMetricCosine (realRow r) (translatedFlag e.1 e.2)
    (ed[j.val]!).1 (ed[j.val]!).2

def chartFactor (r : Fin 40) (e : Cell.Occ) : ℝ :=
  ratioSign (selectedRatio (realRow r) (translatedFlag e.1 e.2)) *
    (Real.sqrt (|signedCosine (realRow r) (translatedFlag e.1 e.2)|^2 - 1))⁻¹

private theorem scalar_column (m : ℝ → ℝ) (c t u : ℝ)
    (hb : m 0 = c) (gt : 1 < c) (hm : DifferentiableAt ℝ m 0)
    (hd : HasDerivAt (fun x => t * Real.arcosh (m x)) u 0) :
    t * (Real.sqrt (c^2 - 1))⁻¹ * deriv m 0 = u := by
  have gt' : 1 < m 0 := by rw [hb]; exact gt
  have h := ((Real.hasDerivAt_arcosh gt').comp 0 hm.hasDerivAt).const_mul t
  have he := h.unique hd
  rw [hb] at he
  rw [mul_assoc]
  exact he

private theorem generic_rate (r : Nat × Nat) (hr : r ∈ EPRLFixedAreaComplement.MicroscopicStencil.actualRows)
    (F : Flag) (hf : F ∈ faceFlags r.1 r.2) (a b : Nat) :
    ratioSign (selectedRatio r F) * (Real.sqrt (|signedCosine r F|^2 - 1))⁻¹ *
      deriv (nativeSignedMetricCosine r F a b) 0 =
    Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2) * ((729/4096:ℝ) *
      (clearedWedge (wedgeDataI r.1 r.2 F) (baryI F.order a) (baryI F.order b):ℝ)) := by
  obtain ⟨h0,v,_,hv⟩ := native_cosine_jets r hr F hf a b
  have hb : nativeSignedMetricCosine r F a b 0 = |signedCosine r F| :=
    h0.symm.trans (base_hinge_frame_cosine r hr F hf a b)
  apply scalar_column _ _ _ _ hb (actual_future_cosine r hr F hf).2 hv.differentiableAt
  have hd := (native_wedge_derivative r hr F hf a b).const_mul
    (Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun t => (native_signed_metric_point r hr F hf a b t).symm))

theorem gram_column_rate (r : Fin 40) (e : Cell.Occ) (he : e ∈ Cell.visits r)
    (j : Fin 10) :
    chartFactor r e * deriv (nativeGramColumn r e j) 0 =
      2 * hingeArea r * (729/4096:ℝ) * (localWedgeCoeff e.1 e.2 j:ℝ) := by
  have h := (physical_visit_iff r e.1 e.2).mp he
  have hf := liveTranslatedMem r e.1 e.2 h
  unfold chartFactor nativeGramColumn localWedgeCoeff
  rw [generic_rate _ (actual_row_mem r) _ hf, hingeGram_area_join, (actual_row_slot r e.1 e.2).mp h]
  cases ep : ed[j.val]! with
  | mk u v =>
    dsimp only
    ring

def squaredRatio (w : HanSpinor.Wedge) : ℝ :=
  sizeSq (transport w.Y w.z) / sizeSq (transport w.X w.z)

def gramSpeed (r : Fin 40) (e : Cell.Occ) (p : Fin 10 → ℝ) :=
  ∑ j : Fin 10, p j * deriv (nativeGramColumn r e j) 0

/-- The data tested here are the two frame normals, the sign at the
reference, and the CP¹ stationary equations. No spin-row or phase
derivative is an input. -/
def FrameMotion (r : Fin 40) (e : Cell.Occ) (p : Fin 10 → ℝ)
    (W : ℝ → HanSpinor.Wedge) : Prop :=
  coshBetween (W 0).X (W 0).Y = |signedCosine (realRow r) (translatedFlag e.1 e.2)| ∧
  HasDerivAt (fun t => coshBetween (W t).X (W t).Y) (gramSpeed r e p) 0 ∧
  (∀ᶠ t in 𝓝 (0:ℝ), (W t).z ≠ (0,0) ∧
    (∀ v, tangentGap (W t).X (W t).Y (W t).z v = 0) ∧
    ratioSign (squaredRatio (W t)) =
      ratioSign (selectedRatio (realRow r) (translatedFlag e.1 e.2)))

private theorem log_chain (f l : ℝ → ℝ)
    (p coeff v : Fin 10 → ℝ) (σ c : ℝ) (h0 : f 0 = c) (h1 : 1 < c)
    (hc : HasDerivAt f (∑ j, p j * v j) 0)
    (he : l =ᶠ[𝓝 (0:ℝ)] fun t => σ * Real.arcosh (f t))
    (hcol : ∀ j, σ * (Real.sqrt (c^2-1))⁻¹ * v j = coeff j) :
    HasDerivAt l (∑ j, p j * coeff j) 0 := by
  have hh : 1 < f 0 := by rw [h0];exact h1
  have ht : HasDerivAt (fun t => σ * Real.arcosh (f t))
      (σ * ((Real.sqrt ((f 0)^2-1))⁻¹ * ∑ j, p j * v j)) 0 :=
    ((Real.hasDerivAt_arcosh hh).comp 0 hc).const_mul σ
  refine (ht.congr_of_eventuallyEq he).congr_deriv ?_
  rw [h0, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← hcol j]; ring

private theorem basic_rate (W : ℝ → HanSpinor.Wedge)
    (p coeff v : Fin 10 → ℝ) (σ c : ℝ)
    (h0 : coshBetween (W 0).X (W 0).Y = c) (hc0 : 1 < c)
    (hc : HasDerivAt (fun t => coshBetween (W t).X (W t).Y) (∑ j, p j * v j) 0)
    (hk : ∀ᶠ t in 𝓝 (0:ℝ), (W t).z ≠ (0,0) ∧
      (∀ u, tangentGap (W t).X (W t).Y (W t).z u = 0) ∧ ratioSign (squaredRatio (W t)) = σ)
    (hcol : ∀ j, σ * (Real.sqrt (c^2-1))⁻¹ * v j = coeff j) :
    HasDerivAt (fun t => Real.log (squaredRatio (W t))) (∑ j, p j * coeff j) 0 := by
  have he : (fun t => Real.log (squaredRatio (W t))) =ᶠ[𝓝 0]
      fun t => σ * Real.arcosh (coshBetween (W t).X (W t).Y) := by
    filter_upwards [hk] with t ht
    exact (log_from_critical (W t) ht.1 ht.2.1).trans
      (congrArg (fun k => k * Real.arcosh (coshBetween (W t).X (W t).Y)) ht.2.2)
  exact log_chain (fun t => coshBetween (W t).X (W t).Y) _ p coeff v σ c h0 hc0 hc he hcol

theorem metric_rapidity (r : Fin 40) (e : Cell.Occ) (he : e ∈ Cell.visits r)
    (p : Fin 10 → ℝ) (W : ℝ → HanSpinor.Wedge) (hw : FrameMotion r e p W) :
    HasDerivAt (fun t => Real.log (squaredRatio (W t)))
      (∑ j : Fin 10, p j * (2 * hingeArea r * (729/4096:ℝ) *
        (localWedgeCoeff e.1 e.2 j:ℝ))) 0 := by
  have hf := liveTranslatedMem r e.1 e.2 ((physical_visit_iff r e.1 e.2).mp he)
  exact basic_rate W p _ (fun j => deriv (nativeGramColumn r e j) 0)
    (ratioSign (selectedRatio (realRow r) (translatedFlag e.1 e.2))) _
    hw.1 (actual_future_cosine _ (actual_row_mem r) _ hf).2
    hw.2.1 hw.2.2 (gram_column_rate r e he)

variable (S : Fin 24 → CriticalConfiguration) (B : ∀ f, NativeBoundaryChart (S f))

def opt (q : Torus) (x : Rods) (e : Cell.Occ) (j : Fin 10) : ℂ :=
  opticalLocalRods q x e.1 j / basePhase q (triBase (triInc e.1 e.2))
def component (c : Bool) (z : ℂ) : ℝ := if c then z.im else z.re

private theorem smooth_phase {d : EndData} (ha : d.1.1 ≠ (0,0)) (hb : d.1.2 ≠ (0,0)) :
    DifferentiableAt ℝ (fun x : EndData => phaseAngle x.1.1 x.1.2) d := by
  have hi : DifferentiableAt ℝ (fun y : EndData => y) d := differentiableAt_id
  have h1 : DifferentiableAt ℝ (fun x : EndData => sizeSq x.1.1) d :=
    (size_smooth.differentiable (by norm_num) _).comp d hi.fst.fst
  have h2 : DifferentiableAt ℝ (fun x : EndData => sizeSq x.1.2) d :=
    (size_smooth.differentiable (by norm_num) _).comp d hi.fst.snd
  have hh : DifferentiableAt ℝ (fun x : EndData => sizeSq x.1.2 / sizeSq x.1.1) d := by
    simp only [div_eq_mul_inv]
    exact h2.mul (h1.inv (sizeSq_pos ha).ne')
  exact hh.log (div_pos (sizeSq_pos hb) (sizeSq_pos ha)).ne'

theorem read_rate (r : Fin 40) (V : Cell.Occ → FullLocalDomain)
    (W : Cell.Occ → ℝ → HanSpinor.Wedge) (hw : ReggeMotion S B r V W)
    (e : Cell.Occ) (he : e ∈ Cell.visits r) (p : Fin 10 → ℝ)
    (hF : FrameMotion r e p (W e)) :
    rapidity S B V e = ∑ j : Fin 10, p j *
      (2 * hingeArea r * (729/4096:ℝ) * (localWedgeCoeff e.1 e.2 j:ℝ)) := by
  let F := physicalEnds S B V e
  let a := triangleFace e.2
  have h0 : F 0 = ((S e.1).ends a 0, ((S e.1).D.front a,(S e.1).D.back a)) := by
    unfold F physicalEnds
    rw [zero_smul,localEnds_zero]
  have facts := ((S e.1).atlas a).center_facts 0 0 0
  have ha : (F 0).1.1 ≠ (0,0) := by rw [h0,(S e.1).base]; exact facts.1
  have hb : (F 0).1.2 ≠ (0,0) := by rw [h0,(S e.1).base]; exact facts.2.1
  let L := fun d : EndData => phaseAngle d.1.1 d.1.2
  have hl : DifferentiableAt ℝ L (F 0) := smooth_phase ha hb
  have ht := (hw.1 e he).read L hl
  change HasDerivAt (fun t => Real.log (squaredRatio (W e t))) (rapidity S B V e) 0 at ht
  exact ht.unique (metric_rapidity r e he p (W e) hF)


#print axioms gram_column_rate
#print axioms read_rate

end
end LQG.Continuum.EPRLNativeSewnIncidence

/- Agreement -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open EPRLNativeWedgeDerivative EPRLNativeNodeClosure EPRLNativeVertexHessian
open EPRLNativeFullChart EPRLNativeFixedAreaInverse
open EPRLNativeFiveGramChart EPRLNativeConcreteBoundaryChart
open LQG.SpinFoam.SharedPhase
open Complex Filter Matrix Finset
open scoped BigOperators Matrix Matrix.Norms.Operator Topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- Real and imaginary parts of the actual Schur lift, in local
coordinates. The geometric conditions involve endpoint jets, oriented
frame Gram data, and matching spacelike edges in each simplex. -/
def ReggeFamily (S : Fin 24 → CriticalConfiguration) (B : ∀ f, NativeBoundaryChart (S f))
    (g : ℝ) : Prop :=
  ∀ (q : Torus) (x : Rods) (r : Fin 40) (c : Bool), ∃ W,
    ReggeMotion S B r (velocity S B g q x c) W ∧
    ∀ e ∈ Cell.visits r, FrameMotion r e (fun j => component c (opt q x e j)) (W e)

private theorem split6 (a : Fin 10 → ℝ) (p : Fin 10 → ℂ) :
    ((∑ j, (p j).re * a j : ℝ) : ℂ) + I * ((∑ j, (p j).im * a j : ℝ) : ℂ) =
      ∑ j, (a j:ℂ) * p j := by
  simp only [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [show ((p j).re:ℂ) * (a j:ℂ) + I * (((p j).im:ℂ) * (a j:ℂ)) =
    (a j:ℂ) * (((p j).re:ℂ) + ((p j).im:ℂ)*I) by ring, Complex.re_add_im]

variable (S : Fin 24 → CriticalConfiguration) (B : ∀ f, NativeBoundaryChart (S f))

theorem actual_boost_sum (g : ℝ) (reg : ReggeFamily S B g)
    (q : Torus) (x : Rods) (r : Fin 40) (e : Cell.Occ) (he : e ∈ Cell.visits r) :
    I * (g:ℂ) * ((rapidity S B (velocity S B g q x false) e:ℂ) +
      I * (rapidity S B (velocity S B g q x true) e:ℂ)) =
      nativeCost g r * localCoeff q x e.1 e.2 := by
  obtain ⟨U,hu,fu⟩ := reg q x r false
  obtain ⟨V,hv,fv⟩ := reg q x r true
  rw [read_rate S B r _ U hu e he _ (fu e he),
      read_rate S B r _ V hv e he _ (fv e he)]
  simp only [component, Bool.false_eq_true, ite_false, ite_true]
  rw [split6 (fun j => 2 * hingeArea r * (729/4096:ℝ) * (localWedgeCoeff e.1 e.2 j:ℝ)) (opt q x e)]
  unfold nativeCost localCoeff
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold opt
  push_cast
  ring

theorem han_local_agreement (g : ℝ)
    (one : ∀ f e, (S f).D.twoSpin e = 1)
    (frame : ∀ f, (S f).D.frame = nativeFrame (actualFlag f) (actual_flag_mem f))
    (reg : ReggeFamily S B g) :
    LocalAgreement g (physicalPencil S B g) := by
  apply (localAgreement_iff_defect_sum_zero _ _).mpr
  intro q x r
  let a := angularResponse S B (velocity S B g q x false)
  let b := angularResponse S B (velocity S B g q x true)
  have za : ((Cell.visits r).map a).sum = 0 := by
    obtain ⟨W,h,_⟩ := reg q x r false
    exact actual_angular_vanishes S B r _ W h
  have zb : ((Cell.visits r).map b).sum = 0 := by
    obtain ⟨W,h,_⟩ := reg q x r true
    exact actual_angular_vanishes S B r _ W h
  have aux (l : List Cell.Occ) (sub : ∀ e ∈ l, e ∈ Cell.visits r) :
      (l.map (physicalRowDefect g (physicalPencil S B g) q x r)).sum =
      (l.map a).sum + I * (l.map b).sum := by
    induction l with
    | nil => simp
    | cons e l ih =>
      have ht := ih (fun k hk => sub k (List.mem_cons_of_mem _ hk))
      have hr := schur_separation S B g q x r one frame e
      dsimp only at hr
      rw [actual_boost_sum S B g reg q x r e (sub e (by simp)),sub_self,add_zero] at hr
      simp only [List.map_cons,List.sum_cons,hr,ht]
      change (a e + I * b e) + _ = _
      ring
  rw [aux _ (fun _ h => h),za,zb,mul_zero,add_zero]

/-- Fixed-area invertibility on Han's geometric sector. No 300 shape-row
equations are required and no matrix inverse bound is supplied. -/
theorem han_physical_inverse (g : ℝ) (hg : g ≠ 0)
    (one : ∀ f e, (S f).D.twoSpin e = 1)
    (frame : ∀ f, (S f).D.frame = nativeFrame (nativeFlagOf f) (native_flagOf_mem f))
    (hclose : ∀ f a k,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k ((S f).D.front e)
      else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k ((S f).D.back e) else 0)=0)
    (hB : ∀ f a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin (B f) a i x)=1) ∧
      fiveGram (chartTetraNormal (B f) a x)=fiveGram (nativeTetraNormal (S f) a)+x)
    (reg : ReggeFamily S B g) :
    (∀ q,IsUnit (restrictHessian (sewnHessian q (physicalPencil S B g)))) ∧
      ∃ C:ℝ,0<C ∧ ∀ q,‖(restrictHessian (sewnHessian q (physicalPencil S B g)))⁻¹‖≤C := by
  obtain ⟨nn,ker⟩ := physical_all_loss_kernel g S B one frame hclose hB
  have hF : ∀ f,(S f).D.frame = nativeFrame (actualFlag f) (actual_flag_mem f) := by
    intro f
    have eq (a b : Flag) (ha : a ∈ nativeFlags) (hb : b ∈ nativeFlags) (e : a = b) :
        nativeFrame a ha = nativeFrame b hb := by subst b; rfl
    exact (frame f).trans (eq _ _ _ _ (actual_native_flag_join f).symm)
  exact spin_inverse_of_agreement g hg _ nn ker (han_local_agreement S B g one hF reg)

#print axioms actual_boost_sum
#print axioms han_local_agreement
#print axioms han_physical_inverse

end
end LQG.Continuum.EPRLNativeSewnIncidence
