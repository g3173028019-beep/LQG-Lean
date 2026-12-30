import LQG.Continuum.EPRLOriginalAngularLinearization
import LQG.Continuum.EPRLOriginalGroupLinearization
import LQG.SpinFoam.PhysicalWedgeSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace LQG.Continuum.EPRLOriginalMixedProbe
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open Complex Filter
open scoped Topology ComplexConjugate
abbrev EndData := (Spinor × Spinor) × (Spinor × Spinor)
abbrev ProbeData := ℝ × EndData × EndData

def actualKernel (gamma:ℝ) (x:EndData):ℂ :=
  coherentKernel 1 (gamma/2) x.1.1 x.1.2 x.2.1 x.2.2

theorem actualKernel_smooth (gamma:ℝ) (x:EndData)
    (ha:x.1.1≠(0,0)) (hb:x.1.2≠(0,0)):
    ContDiffAt ℝ 2 (actualKernel gamma) x := by
  let u (y:EndData):=sizeSq y.1.1
  let v (y:EndData):=sizeSq y.1.2
  have U:ContDiffAt ℝ 2 u x:=(size_smooth.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have V:ContDiffAt ℝ 2 v x:=(size_smooth.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  have A:0<u x:=sizeSq_pos ha
  have B:0<v x:=sizeSq_pos hb
  have T:ContDiffAt ℝ 2 (fun y=>Real.log (v y/u y)) x:=(V.div U A.ne').log (div_pos B A).ne'
  have phase:ContDiffAt ℝ 2 (fun y=>Complex.exp (↑((gamma/2)*Real.log (v y/u y))*I)) x:=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul T)).mul contDiffAt_const).cexp
  have den:ContDiffAt ℝ 2 (fun y=>((Real.sqrt (u y*v y):ℝ):ℂ)) x:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((U.mul V).sqrt (mul_pos A B).ne')
  have d0:((Real.sqrt (u x*v x):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos A B)).ne'
  have left:ContDiffAt ℝ 2 (fun y:EndData=>herm y.1.1 y.2.1) x:=by
    unfold herm
    exact ((Complex.conjCLE.contDiff.contDiffAt.comp x (by fun_prop)).mul (by fun_prop)).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp x (by fun_prop)).mul (by fun_prop))
  have right:ContDiffAt ℝ 2 (fun y:EndData=>herm (antipode y.2.2) y.1.2) x:=by
    simp only [herm,antipode,map_neg,starRingEnd_self_apply]
    fun_prop
  have ang:ContDiffAt ℝ 2 (fun y:EndData=>angular y.1.1 y.1.2 y.2.1 y.2.2) x:=by
    simp only [angular,div_eq_mul_inv]
    exact (left.mul right).mul ((contDiffAt_inv (𝕜:=ℝ) d0).comp x den)
  exact phase.mul (ang.pow 1)

def probeFormula (gamma:ℝ) (D:ProbeData):ℝ :=
  ((2*D.1) • (fderiv ℝ (actualKernel gamma) D.2.1 D.2.2 /
    actualKernel gamma D.2.1)).im

theorem probeFormula_differentiable (gamma:ℝ) (D:ProbeData)
    (ha:D.2.1.1.1≠(0,0)) (hb:D.2.1.1.2≠(0,0))
    (hk:actualKernel gamma D.2.1≠0):
    DifferentiableAt ℝ (probeFormula gamma) D := by
  have H:=actualKernel_smooth gamma D.2.1 ha hb
  have H1:ContDiffAt ℝ 1 (fderiv ℝ (actualKernel gamma)) D.2.1 := H.fderiv_right (by norm_num)
  have F:ContDiffAt ℝ 1 (fun d:ProbeData=>fderiv ℝ (actualKernel gamma) d.2.1) D :=
    H1.comp D (contDiffAt_fst.comp D contDiffAt_snd)
  have G:ContDiffAt ℝ 1 (fun d:ProbeData=>fderiv ℝ (actualKernel gamma) d.2.1 d.2.2) D :=
    F.clm_apply (contDiffAt_snd.comp D contDiffAt_snd)
  have K:ContDiffAt ℝ 1 (fun d:ProbeData=>actualKernel gamma d.2.1) D :=
    (H.of_le (by norm_num)).comp D (contDiffAt_fst.comp D contDiffAt_snd)
  have J:ContDiffAt ℝ 1 (fun d:ProbeData=>2*d.1) D := contDiffAt_const.mul contDiffAt_fst
  have HK: (fun d:ProbeData=>actualKernel gamma d.2.1) D ≠ 0 := hk
  have Q:ContDiffAt ℝ 1 (fun d:ProbeData=>fderiv ℝ (actualKernel gamma) d.2.1 d.2.2 / actualKernel gamma d.2.1) D := by
    simp_rw [div_eq_mul_inv]
    exact G.mul (K.inv HK)
  have P:=Complex.imCLM.contDiff.contDiffAt.comp D (J.smul Q)
  exact P.differentiableAt (by norm_num)

/-- The formula is the actual normalized original mixed directional probe,
for every C¹ probe with the indicated first endpoint jets, even OFF alignment. -/
theorem original_probe_formula (gamma j:ℝ) (D W:EndData) {q:ℝ→EndData}
    (h0:q 0=D) (hW:HasDerivAt q W 0)
    (ha:D.1.1≠(0,0)) (hb:D.1.2≠(0,0))
    (hk:actualKernel gamma D≠0) :
    (deriv (fun s=>(2*j) • Complex.log (actualKernel gamma (q s)/actualKernel gamma (q 0))) 0).im =
      probeFormula gamma (j,D,W) := by
  let K := actualKernel gamma
  have H: DifferentiableAt ℝ K D := (actualKernel_smooth gamma _ ha hb).differentiableAt (by norm_num)
  have hK:=H.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW h0.symm
  have hK0:K (q 0)≠0:=h0 ▸ hk
  have hL:HasDerivAt (fun s=>Complex.log (K (q s)/K (q 0)))
      (fderiv ℝ K D W/K (q 0)) 0 := by
    have h:= (hK.div_const (K (q 0))).clog_real (by change K (q 0)/K (q 0) ∈ slitPlane; rw [div_self hK0]; exact one_mem_slitPlane)
    have hd : fderiv ℝ K D W / K (q 0) / (K (q 0)/K (q 0)) = fderiv ℝ K D W / K (q 0) := by rw [div_self hK0,div_one]
    exact h.congr_deriv hd
  have hD := (hL.const_smul (2*j)).deriv
  change deriv (fun s=>(2*j) • Complex.log (K (q s)/K (q 0))) 0 = _ at hD
  change (deriv (fun s=>(2*j) • Complex.log (K (q s)/K (q 0))) 0).im = _
  rw [hD]
  simp [probeFormula,K,h0]

theorem probe_first_jet_transfer (gamma:ℝ) {D E:ℝ→ProbeData} {v:ProbeData}
    (h0:E 0=D 0) (hD:HasDerivAt D v 0) (hE:HasDerivAt E v 0)
    (ha:(D 0).2.1.1.1≠(0,0)) (hb:(D 0).2.1.1.2≠(0,0))
    (hk:actualKernel gamma (D 0).2.1≠0) :
    deriv (fun t=>probeFormula gamma (D t)) 0 =
    deriv (fun t=>probeFormula gamma (E t)) 0 := by
  have H := (probeFormula_differentiable gamma (D 0) ha hb hk).hasFDerivAt
  exact (H.comp_hasDerivAt 0 hD).deriv.trans (H.comp_hasDerivAt_of_eq 0 hE h0.symm).deriv.symm


/-- The original CP1 probe is a specialization of the same smooth mixed
probe on the original four spinors and common projective tangent. -/
theorem angular_probe_formula (gamma j:ℝ) (X Y:Frame) (z xi eta w:Spinor)
    (hz:z≠(0,0))
    (hk:actualKernel gamma ((transport X z,transport Y z),(xi,eta))≠0) :
    originalAngularProbe gamma j X Y z xi eta w =
      probeFormula gamma (j, ((transport X z,transport Y z),(xi,eta)),
        ((transport X w,transport Y w),(0,0))) := by
  let q : ℝ→EndData:=fun s=>((transport X (spinLine z w s),transport Y (spinLine z w s)),(xi,eta))
  have hLine (a b:Spinor): HasDerivAt (spinLine a b) b 0 := by
    have hc:(HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 0):=(hasDerivAt_id (0:ℝ)).ofReal_comp
    have h1:HasDerivAt (fun s:ℝ=>a.1+(s:ℂ)*b.1) b.1 0 := by simpa using (hc.mul_const b.1).const_add a.1
    have h2:HasDerivAt (fun s:ℝ=>a.2+(s:ℂ)*b.2) b.2 0 := by simpa using (hc.mul_const b.2).const_add a.2
    exact h1.prodMk h2
  have hq:HasDerivAt q ((transport X w,transport Y w),(0,0)) 0 := by
    unfold q
    simp_rw [transport_spinLine]
    exact ((hLine _ _).prodMk (hLine _ _)).prodMk (hasDerivAt_const 0 (xi,eta))
  have H:=original_probe_formula gamma j _ _ (q:=q) (by simp [q]) hq
    (transport_ne_zero X hz) (transport_ne_zero Y hz) hk
  exact H

/-- The original Lorentz-group probe specializes to the identical
off-alignment smooth formula using the genuine movingEnd velocity. -/
theorem group_probe_formula (gamma j:ℝ) (X Y:Frame) (V W:Mat2)
    (v:V.trace=0) (w:W.trace=0) (z xi eta:Spinor) (hz:z≠(0,0))
    (hk:actualKernel gamma ((transport X z,transport Y z),(xi,eta))≠0) :
    originalGroupProbe gamma j X Y V W z xi eta =
      probeFormula gamma (j, ((transport X z,transport Y z),(xi,eta)),
        ((endVelocity X V z 0,endVelocity Y W z 0),(0,0))) := by
  let q : ℝ→EndData:=fun s=>((movingEnd X V (fun _=>z) s,movingEnd Y W (fun _=>z) s),(xi,eta))
  have hq:HasDerivAt q ((endVelocity X V z 0,endVelocity Y W z 0),(0,0)) 0 :=
    ((moving_slope X V v (hasDerivAt_const 0 z)).prodMk
      (moving_slope Y W w (hasDerivAt_const 0 z))).prodMk (hasDerivAt_const 0 (xi,eta))
  exact original_probe_formula gamma j _ _ (q:=q) (by simp [q,moving_zero]) hq
    (transport_ne_zero X hz) (transport_ne_zero Y hz) hk

#print axioms angular_probe_formula
#print axioms group_probe_formula

#print axioms actualKernel_smooth
#print axioms original_probe_formula
#print axioms probe_first_jet_transfer
end
end LQG.Continuum.EPRLOriginalMixedProbe
