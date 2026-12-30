import LQG.Geometry.DipoleShapeTomographicBasis
/-! Bridge actual local positive density coefficients to a full joint
tensor coefficient array, not just a list of predicted correlations.
Local coefficients carry a factor 24; joint ones carry 576. -/
namespace LQG.Geometry.DipoleProductDensity
open Lean.Grind
open LQG.Geometry.TetraShapeMagnetic LQG.Geometry.TetraShapePolarization
open LQG.Geometry.TetraShapeTomography LQG.Geometry.HermitianSpinorCriterion
open LQG.Geometry.DipoleShapeTomographicBasis LQG.Geometry.DipoleSeparableShapeBound
variable {R C:Type} [Field R] [Field C]
attribute [local instance] Semiring.natCast Ring.intCast

def localValue (x:Shape R) : Obs→R
  | .unit=>1 | .angle01=>x .e01 | .angle12=>x .e12 | .orient=>x .orientation
def localCoeff (e:Inclusion R C) (i:C) (x:Shape R) : Pos→C
  | .ss=>3*(e.f (x .e01)+1) | .tt=>1-e.f (x .e01)
  | .st=>e.f (x .e02)-e.f (x .e12)+i*e.f (x .orientation)
  | .ts=>e.f (x .e02)-e.f (x .e12)-i*e.f (x .orientation)

theorem positive_coeffs (e:Inclusion R C) (i:C) (x:Shape R) (hp:prepared x) :
    ∃s:List (State R),s.length≤2 ∧ H s=1 ∧
      localCoeff e i x .ss=24*e.f (sumF s X) ∧ localCoeff e i x .tt=24*e.f (sumF s Y) ∧
      localCoeff e i x .st=24*(e.f (sumF s TetraShapePolarization.C)+i*e.f (sumF s D)) ∧
      localCoeff e i x .ts=24*(e.f (sumF s TetraShapePolarization.C)-i*e.f (sumF s D)) := by
  obtain ⟨s,len,hh,hb1,hb2,hb3,hq⟩:=hp
  have z:=reconstruct s
  rw [hh,hb1,hb2,hb3,hq] at z
  have hnat (n:Nat) : e.f (n:R)=(n:C) := by
    induction n with
    | zero=>simpa only [Semiring.natCast_zero] using e.zero
    | succ n ih=>simp only [Semiring.natCast_succ,e.add,e.one,ih]
  have e8:e.f (8:R)=8:=by simpa only [Semiring.natCast_eq_ofNat] using hnat 8
  have e24:e.f (24:R)=24:=by simpa only [Semiring.natCast_eq_ofNat] using hnat 24
  have e2:e.f (2:R)=2:=by simpa only [Semiring.natCast_eq_ofNat] using hnat 2
  have h1:=congrArg e.f z.1;have h2:=congrArg e.f z.2.1
  have h3:=congrArg e.f z.2.2.1;have h4:=congrArg e.f z.2.2.2.1
  simp only [e.add,e.one,e.mul,inc_sub,e8,e24,e2] at h1 h2 h3 h4
  exact ⟨s,len,hh,by unfold localCoeff;grind⟩

theorem single_mean (e:Inclusion R C) (i:C) (hi:i*i= -1) (x:Shape R)
    (hx:x .e01+x .e12+x .e02=0) (o:Obs) :
    response i (localCoeff e i x) o=24*e.f (localValue x o) := by
  have h:=congrArg e.f hx;simp only [e.add,e.zero] at h
  have z:=actual_grams
  cases o <;> simp only [response,form,z.1,z.2.1,z.2.2.1,z.2.2.2.2,select,localCoeff,localValue,e.one] <;> grind

theorem resp_add (i:C) (x y:Pos→C) (c d:C) (o:Obs) :
    response i (fun p=>c*x p+d*y p) o=c*response i x o+d*response i y o := by
  unfold response;grind
theorem resp_scale (i:C) (x:Pos→C) (c:C) (o:Obs) :
    response i (fun p=>c*x p) o=c*response i x o := by unfold response;grind

theorem joint_mix (i:C) (x y:Pos→Pos→C) (c d:C) (o q:Obs) :
    joint i (fun p s=>c*x p s+d*y p s) o q=c*joint i x o q+d*joint i y o q := by
  unfold joint;simp only [resp_add]
theorem product (i:C) (x y:Pos→C) (o q:Obs) :
    joint i (fun p t=>x p*y t) o q=response i x o*response i y q := by
  unfold joint;simp only [resp_scale]
  rw [show (fun p=>x p*response i y q)=(fun p=>response i y q*x p) by funext p;grind,resp_scale];grind

def ens (e:Inclusion R C) (i:C) : List (Term R)→Pos→Pos→C
  | [],_,_=>0
  | a::s,p,q=>e.f a.w*(localCoeff e i a.l p*localCoeff e i a.r q)+ens e i s p q

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem ensemble_mean (e:Inclusion R C) (i:C) (hi:i*i= -1) (s:List (Term R)) (hs:allowed s) (o q:Obs) :
    joint i (ens e i s) o q=576*e.f (sumF s (fun t=>t.w*localValue t.l o*localValue t.r q)) := by
  induction s with
  | nil=>simp [ens,joint,response,sumF,e.zero];grind
  | cons a s ih=>
    have hp:=hs a (.head _);have ht:=ih (fun x hx=>hs x (.tail _ hx))
    let L:=localCoeff e i a.l;let P:=localCoeff e i a.r
    have E:ens e i (a::s)=(fun u v=>e.f a.w*(L u*P v)+1*ens e i s u v) := by
      funext u v;simp only [ens,L,P];grind
    rw [E,joint_mix,product,ht,single_mean e i hi a.l hp.2.1.1,single_mean e i hi a.r hp.2.2.1]
    simp only [sumF,List.map_cons,List.sum_cons,e.mul,e.add];grind

#print axioms positive_coeffs
#print axioms ensemble_mean
end LQG.Geometry.DipoleProductDensity
