import LQG.Phenomenology.ShellJunction
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Dust-shell continuity and the printed radius law
In the variables of ShellJunction, the scaled density is
(1−y²)²[−1+y L(y)]. The w=0 continuity equation is equivalent to
L'=1/(1−y²). The log in Eq. (37) of arXiv:2611.14001v1 fails
this test at a single strictly interior rational point. A repaired
family uses L=C+atanh y; no numerical differentiation is used. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter
open scoped Topology
noncomputable section

def primitive (y:ℝ):ℝ:=(log (1+y)-log (1-y))/2
def dustProfile (L:ℝ→ℝ) (y:ℝ):ℝ:=(1-y^2)^2*(-1+y*L y)
def profileSlope (y l d:ℝ):ℝ:= -4*y*(1-y^2)*(-1+y*l)+(1-y^2)^2*(l+y*d)

theorem primitive_tangent {y:ℝ} (hy:0<y) (h1:y<1):HasDerivAt primitive (1/(1-y^2)) y:=by
  have hp:1+y≠0:=by linarith
  have hn:1-y≠0:=by linarith
  have h:=((((hasDerivAt_id y).const_add 1).log hp).sub (((hasDerivAt_id y).const_sub 1).log hn)).div_const 2
  convert h using 1 <;> try rfl
  have hD:1-y^2≠0:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  dsimp;field_simp [hp,hn,hD];ring

theorem dust_tangent {L:ℝ→ℝ} {y d:ℝ} (h:HasDerivAt L d y):
    HasDerivAt (dustProfile L) (profileSlope y (L y) d) y:=by
  have hp:=((((hasDerivAt_id y).fun_pow 2).const_sub 1).fun_pow 2).mul (((hasDerivAt_id y).mul h).const_add (-1))
  convert hp using 1 <;> try rfl
  simp only [profileSlope,Pi.mul_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul];ring

theorem deviation {y:ℝ} (hy:0<y) (h1:y<1) (L:ℝ→ℝ) (d:ℝ):
   profileSlope y (L y) d-eqY 0 y (dustProfile L y)=
     (1-y^2)^2*y*(d-1/(1-y^2)):=by
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  unfold profileSlope eqY dustProfile;field_simp [hy.ne',hd.ne'];ring

theorem corrected_dust (C y:ℝ) (hy:0<y) (h1:y<1):
    let L:=fun z=>C+primitive z
    HasDerivAt (dustProfile L) (eqY 0 y (dustProfile L y)) y:=by
  dsimp only;have h:=dust_tangent ((primitive_tangent hy h1).const_add C)
  have hD:=deviation hy h1 (fun z=>C+primitive z) (1/(1-y^2));simp only [sub_self,mul_zero] at hD
  rw [sub_eq_zero.mp hD] at h;exact h

def printedLog (y:ℝ):ℝ:=log (y/sqrt (1-y^2)+1/(1-y^2))

theorem printed_derivative:HasDerivAt printedLog (625/296:ℝ) (3/5:ℝ):=by
  have hD:HasDerivAt (fun y:ℝ=>1-y^2) (-6/5:ℝ) (3/5:ℝ):=by
    convert ((hasDerivAt_id (3/5:ℝ)).fun_pow 2).const_sub 1 using 1 <;> norm_num
  have hs:sqrt (1-(3/5:ℝ)^2)=4/5:=by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr;norm_num
  have hsD:HasDerivAt (fun y:ℝ=>sqrt (1-y^2)) (-3/4) (3/5):=by
    convert hD.sqrt (by norm_num) using 1 <;> try rfl
    change _=(-6/5:ℝ)/(2*sqrt (1-(3/5:ℝ)^2));rw [hs];norm_num
  have harg:HasDerivAt (fun y:ℝ=>y/sqrt (1-y^2)+1/(1-y^2)) (625/128) (3/5):=by
    convert ((hasDerivAt_id (3/5:ℝ)).div hsD (by simpa only [hs] using (show (4/5:ℝ)≠0 by norm_num))).add
      ((hasDerivAt_const (3/5:ℝ) (1:ℝ)).div hD (by norm_num)) using 1 <;> try rfl
    dsimp only [id,Pi.div_apply];rw [hs];norm_num
  convert harg.log (by rw [hs];norm_num) using 1 <;> try rfl
  rw [hs];norm_num

theorem printed_dust_not_conserved:
    ¬HasDerivAt (dustProfile printedLog) (eqY 0 (3/5) (dustProfile printedLog (3/5))) (3/5):=by
  intro h
  have he:=h.unique (dust_tangent printed_derivative)
  have hD:=deviation (y:=3/5) (by norm_num) (by norm_num) printedLog (625/296)
  rw [he.symm,sub_self] at hD;norm_num at hD

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.printed_dust_not_conserved
#print axioms LQG.Phenomenology.ShellJunction.corrected_dust
