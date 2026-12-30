import LQG.Kinematics.CurvedWilsonLaw
import LQG.Kinematics.MatterDetourALHop
/-! Actual real-analytic AL measure adapter. The offset 1/2+z avoids
mixing an affine edge into the nonlinear curve atlas and is stable under
integer shears. Joint arc measure follows from the existing every_arc
projective-law theorem, without assigning independence to intersecting
endpoints. Fresh Mathlib receipt pending in dependency-limited environment. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.FermionDetour
open Polynomial MeasureTheory PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
open scoped Polynomial
def param (k:ℤ):ℝ:=(k:ℝ)+1/2
theorem param_ne (k:ℤ):param k≠0:=by
 intro h;have e:(2:ℝ)*(k:ℝ)+1=0:=by unfold param at h;linarith
 have t:2*k+1=0:=by exact_mod_cast e
 omega
def curve (k:ℤ):Curve where
 y:=C (param k)*(X-X^2)
 z:=0
 nonlinear:=by
  rintro ⟨m,b,t,c,h,_⟩
  have e:=congrArg (fun p:ℝ[X]=>p.coeff 2) h
  have s:=param_ne k
  simp [affine,coeff_C_mul,coeff_sub,coeff_X_pow,coeff_X,coeff_C] at e
  exact s (by linarith)
def arcFamily (k:ℤ):AnalyticCurve:=(curve k).analytic
theorem shape (k:ℤ) (x:ℝ):
 aSite (arcFamily k) x=![x,param k*(x-x^2),0]:=by
 funext i;fin_cases i <;> simp [aSite,arcFamily,Curve.analytic,curve,evalFn]
theorem distinct:Function.Injective arcFamily:=by
 intro a b h
 have v:=congrFun (congrArg AnalyticCurve.y h) 2
 have eq:param a=param b:=by
  norm_num [arcFamily,Curve.analytic,curve,evalFn] at v;linarith
 unfold param at eq;exact_mod_cast (show (a:ℝ)=(b:ℝ) by linarith)
def chosen:ℤ↪AnalyticCurve:=⟨arcFamily,distinct⟩
theorem joint_measure:
 MeasurePreserving (fun a:Edge→SU2=>fun k:ℤ=>curvedArc a (arcFamily k))
   Curved.law (edgeLaw ℤ):=
 (Cubic.reindex chosen).comp (measurePreserving_snd.comp every_arc)
#print axioms joint_measure
end LQG.Kinematics.Graph.Curved.FermionDetour
