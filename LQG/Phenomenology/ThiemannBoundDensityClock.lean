import Std
namespace LQG.Phenomenology.ThiemannBoundDensityClock
open Lean.Grind Std
def osc (c:Rat):Nat→Rat | 0=>1 | 1=> -c | n+2=> -2*c*osc c (n+1)-osc c n
def sg:Nat→Rat | 0=>1 | n+1=> -sg n
def coeff (c:Rat)(n:Nat):Rat:=osc c n-sg n
theorem initial (c:Rat):coeff c 0=0 ∧ coeff c 1=1-c ∧ coeff c 2+(1+2*c)*coeff c 1=c-1:=by simp [coeff,osc,sg];grind
theorem all_poles (c:Rat)(n:Nat):coeff c (n+3)+(1+2*c)*coeff c (n+2)+(1+2*c)*coeff c (n+1)+coeff c n=0:=by
 unfold coeff
 have h:osc c (n+3)= -2*c*osc c (n+2)-osc c (n+1):=rfl
 have k:osc c (n+2)= -2*c*osc c (n+1)-osc c n:=rfl
 simp only [sg,h,k];grind
theorem true_density (q c:Rat):q*(1+2*c*q+q^2)-q*(c+q)*(1+q)=(1-c)*q*(1-q) ∧
 (1+q)*(1+2*c*q+q^2)=1+(1+2*c)*q+(1+2*c)*q^2+q^3:=by grind
theorem likelihood (u v x y:Rat)(hu:u<v)(hx:x<y):
 0<(1+u*x)*(1+v*y)-(1+u*y)*(1+v*x):=by
 have h:=OrderedRing.mul_pos (show 0<v-u by grind) (show 0<y-x by grind)
 grind
theorem energy_moments (b m2 m4:Rat)(e2:4-4*m2=2*b^2)(e4:6-20*m2+6*m4=2*b^4):
 2*m2=2-b^2 ∧ 3*m4=b^4-5*b^2+7:=by grind
end LQG.Phenomenology.ThiemannBoundDensityClock
#print axioms LQG.Phenomenology.ThiemannBoundDensityClock.all_poles
#print axioms LQG.Phenomenology.ThiemannBoundDensityClock.true_density
#print axioms LQG.Phenomenology.ThiemannBoundDensityClock.likelihood
#print axioms LQG.Phenomenology.ThiemannBoundDensityClock.energy_moments
