import LQG.Kinematics.IntrinsicHolonomyCylinderDensity
import LQG.Kinematics.FullAnalyticDiffVacuum
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
/-! Ergodic crossed holonomy representation: finite holonomy multiplication
and just the translations along one nonzero spatial direction already
have scalar bounded commutant. This is a theorem in the concrete AL
representation, not a uniqueness theorem for representations. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Cylinders
open PL MeasureTheory Translation
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
def symbol (J:Finset Arc) (f:C(J→SU2,ℂ)):Lp ℂ ⊤ law:=Lp.compMeasurePreserving _ (projected J) (ContinuousMap.toLp ⊤ (marginal J) ℂ f)
def holMul (J:Finset Arc) (f:C(J→SU2,ℂ)):Hilbert→L[ℂ]Hilbert:=(ContinuousLinearMap.mul ℂ ℂ).holderL law ⊤ 2 2 (symbol J f)
theorem acts (J:Finset Arc) (f:C(J→SU2,ℂ)) (u:Hilbert):⇑(holMul J f u)=ᵐ[law] (fun A=>f (project J A)*u A):=by
  have x:=Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp ⊤ (marginal J) ℂ f) (projected J)
  have y:=(projected J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=⊤) (𝕜:=ℂ) (marginal J) f)
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) (symbol J f) u,x,y] with A h i j
  change holMul J f u A=symbol J f A*u A at h
  change symbol J f A=_ at i
  change holMul J f u A=f (project J A)*u A
  rw [h,i,j];rfl
theorem cyclic (J:Finset Arc) (f:C(J→SU2,ℂ)):holMul J f (vac 1)=packet J f:=by
  apply Lp.ext;filter_upwards [acts J f (vac 1),represents J f,Lp.coeFn_const 2 law (1:ℂ)] with A x y z
  change vac 1 A=1 at z;change (holMul J f (vac 1)) A=f (project J A)*(vac 1) A at x
  change packet J f A=f (project J A) at y;rw [x,y,z,mul_one]
theorem vac_scaled (c:ℂ):vac c=c • vac 1:=by
  apply Lp.ext;filter_upwards [Lp.coeFn_const 2 law c,Lp.coeFn_const 2 law (1:ℂ),Lp.coeFn_smul c (vac 1)] with A a b e
  change vac c A=c at a;change vac 1 A=1 at b
  rw [a,e];change c=c*vac 1 A;rw [b,mul_one]
theorem scalar_commutant (d:Point) (j:Fin 3) (hd:d j≠0) (T:Hilbert→L[ℂ]Hilbert)
    (hol:∀J f v,T (holMul J f v)=holMul J f (T v))
    (translations:∀t v,T (U (shift d t) v)=U (shift d t) (T v)):
    T=mean (T (vac 1)) • ContinuousLinearMap.id ℂ Hilbert:=by
  let c:=mean (T (vac 1))
  have fixed(t:ℝ):U (shift d t) (T (vac 1))=T (vac 1):=by rw [←translations,invariant]
  have reg:ContinuousAt (fun t=>U (shift d t) (T (vac 1))) 0:=by rw [funext fixed];exact continuousAt_const
  have t1:T (vac 1)=c • vac 1:=((strong_iff d j hd _).mp reg).trans (vac_scaled _)
  let D:=T-c • ContinuousLinearMap.id ℂ Hilbert
  have sub:waves≤D.ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨J,f,rfl⟩
    change T (packet J f)-c • packet J f=0;rw [←cyclic,hol,t1,map_smul,sub_self]
  have all:=waves.topologicalClosure_minimal sub D.isClosed_ker;rw [total] at all
  apply ContinuousLinearMap.ext;intro v;exact sub_eq_zero.mp (all (show v∈(⊤:Submodule ℂ Hilbert) from trivial))
#print axioms cyclic
#print axioms scalar_commutant
end LQG.Kinematics.Graph.AnalyticLines.Cylinders
