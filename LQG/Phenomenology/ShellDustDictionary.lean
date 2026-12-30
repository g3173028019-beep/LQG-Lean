import LQG.Phenomenology.ShellDustConservation
import LQG.Phenomenology.ShellDustAsymptotics
import Mathlib.Analysis.Calculus.MeanValue

/-! # All conserved dust branches and their original-radius formulae
With r=x/x₀, the corrected log is log(√(r−1)+√r); the printed one has
r instead of √r in the second summand. The conserved branches differ
only by an additive constant inside the corrected bracket. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter
open scoped Topology
noncomputable section

theorem dust_complete (s:ℝ→ℝ) (hs:∀y∈Ioo 0 1,HasDerivAt s (eqY 0 y (s y)) y):
    ∃C:ℝ,∀y∈Ioo 0 1,s y=dustProfile (fun z=>C+primitive z) y:=by
  let J:ℝ→ℝ:=fun y=>(s y/(1-y^2)^2+1)/y
  have hpos (y:ℝ) (hy:y∈Ioo 0 1):0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0<1+y by linarith [hy.1])]
  have repr (y:ℝ) (hy:y∈Ioo 0 1):dustProfile J y=s y:=by
    unfold dustProfile J;field_simp [hy.1.ne',(hpos y hy).ne'];ring
  have hJ (y:ℝ) (hy:y∈Ioo 0 1):HasDerivAt J (1/(1-y^2)) y:=by
    have hdiff:DifferentiableAt ℝ J y:=by
      unfold J;have hsy: DifferentiableAt ℝ s y:=(hs y hy).differentiableAt
      fun_prop (disch:=first | exact hy.1.ne' | positivity [hpos y hy])
    have hR:dustProfile J =ᶠ[𝓝 y] s:=by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz;exact repr z hz
    have h0:HasDerivAt (dustProfile J) (eqY 0 y (s y)) y:=(hs y hy).congr_of_eventuallyEq hR
    have he:profileSlope y (J y) (deriv J y)=eqY 0 y (dustProfile J y):=by
      rw [repr y hy];exact (dust_tangent hdiff.hasDerivAt).unique h0
    have h:=deviation hy.1 hy.2 J (deriv J y);rw [he,sub_self] at h
    have hc:deriv J y=1/(1-y^2):=sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (hpos _ hy).ne') hy.1.ne'))
    rw [←hc];exact hdiff.hasDerivAt
  have hd (y:ℝ) (hy:y∈Ioo 0 1):HasDerivAt (fun z=>J z-primitive z) 0 y:=by
    simpa only [sub_self] using (hJ y hy).fun_sub (primitive_tangent hy.1 hy.2)
  obtain ⟨C,hC⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun y hy=>(hd y hy).differentiableAt.differentiableWithinAt) (fun y hy=>(hd y hy).deriv)
  refine ⟨C,?_⟩;intro y hy;rw [←repr y hy];unfold dustProfile
  have he:=hC y hy;change J y-primitive y=C at he;rw [show J y=C+primitive y by linarith]

theorem dictionary (b:Bool) (C y:ℝ) (hy:0<y) (h1:y<1):
    let L:=fun z=>C+(if b then printedLog z else primitive z)
    scaledDust b C (1/(1-y^2))=dustProfile L y/(1-y^2):=by
  let d:=1-y^2
  have hd:0<d:=by dsimp [d];nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  have hs:0<sqrt d:=sqrt_pos.mpr hd
  have hsq:sqrt d^2=d:=sq_sqrt hd.le
  have hq:sqrt (1-1/(1/d))=y:=by simp [d,hy.le]
  have hA:sqrt (1/d-1)=y/sqrt d:=by
    apply (Real.sqrt_eq_iff_eq_sq (by have h:d≤1:=by dsimp [d];nlinarith [sq_nonneg y]
                                      exact sub_nonneg.mpr ((one_le_div hd).mpr h)) (by positivity)).mpr
    rw [div_pow,hsq];field_simp [hd.ne'];dsimp [d];ring
  have hB:sqrt (1/d)=1/sqrt d:=by rw [Real.sqrt_div zero_le_one,Real.sqrt_one]
  have hL:log (logArg b (1/d))=if b then printedLog y else primitive y:=by
    cases b
    · change log (sqrt (1/d-1)+sqrt (1/d))=primitive y
      rw [hA,hB,←add_div,Real.log_div (by positivity) hs.ne',Real.log_sqrt hd.le]
      have hId:d=(1+y)*(1-y):=by dsimp [d];ring
      rw [hId,Real.log_mul (by positivity) (by linarith)]
      unfold primitive;rw [add_comm y 1];ring
    · change log (sqrt (1/d-1)+1/d)=printedLog y;rw [hA];rfl
  change (-1+sqrt (1-1/(1/d))*(C+log (logArg b (1/d))))/(1/d)=d^2*(-1+y*(C+(if b then printedLog y else primitive y)))/d
  rw [hq,hL];field_simp

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.dust_complete
#print axioms LQG.Phenomenology.ShellJunction.dictionary
