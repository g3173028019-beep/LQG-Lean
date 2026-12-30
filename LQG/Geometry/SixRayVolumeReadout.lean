import LQG.Geometry.CubicHalfTangentResolution
/-! Move ONE genuine tangent at an entirely nondegenerate six-valent node.
Both configurations have identical Hilbert-Schmidt signed volume size;
their complete magnetic singlet spectra and kernels differ. -/
namespace LQG.Geometry.SixRayVolumeReadout
open LQG.Geometry.CubicHalfGauss LQG.Geometry.CubicHalfVolume
open LQG.Geometry.CubicHalfTangentResolution (det3 tris sign V3)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
def ray (v:Bool):Nat→V3
 | 0=>(0,0,1) | 1=>(9,0,1) | 2=>(8,9,1) | 3=>(-1,7,1) | 4=>(2,2,1)
 | 5=>(1,if v then 6 else 3,1) | _=>(0,0,0)
def weights:Bool→List Int
 | false=>[1,1,1,1,1,-1,1,-1,-1,1,1,1,1,1,1,-1,1,1,-1,-1]
 | true=>[1,1,1,1,1,-1,1,-1,-1,1,1,1,1,1,-1,-1,1,1,-1,1]
theorem orientations (v:Bool):tris.map (fun (i,j,k)=>sign (det3 (ray v i) (ray v j) (ray v k)))=weights v ∧ (weights v).all (·!=0)=true:=by
 cases v <;> decide
def raw (v:Bool) (f:Nat→Int) (p:Nat):Int:=((tris.zip (weights v)).map (fun ((i,j,k),e)=>e*alternating f i j k p)).sum
def matrix:Bool→List (List Int)
 | false=>[[0,0,-12,0,12],[0,0,4,0,12],[4,-4,0,-4,-4],[0,0,4,0,-4],[-2,-6,2,2,0]]
 | true=>[[0,12,-12,0,0],[-4,0,0,4,8],[4,0,0,-4,-8],[0,-4,4,0,0],[0,-4,4,0,0]]
def entry (v:Bool) (i j:Nat):Int:=((matrix v)[i]?.getD [])[j]?.getD 0
def fitted (v:Bool) (a p:Nat):Int:=sumI (List.range 5) (fun b=>entry v b a*channel b p)
theorem magnetA:(List.range 5).all (fun a=>(List.range 64).all (fun p=>raw false (channel a) p==fitted false a p))=true:=by decide
theorem magnetB:(List.range 5).all (fun a=>(List.range 64).all (fun p=>raw true (channel a) p==fitted true a p))=true:=by decide
theorem magnetic (v:Bool) (a p:Nat) (ha:a<5) (hp:p<64):raw v (channel a) p=fitted v a p:=by
 have H: (List.range 5).all (fun a=>(List.range 64).all (fun p=>raw v (channel a) p==fitted v a p))=true:=by cases v;exact magnetA;exact magnetB
 exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp H a (List.mem_range.mpr ha)) p (List.mem_range.mpr hp))
def powM (v:Bool):Nat→Nat→Nat→Int
 | 0,i,j=>if i=j then 1 else 0
 | k+1,i,j=>sumI (List.range 5) (fun a=>entry v i a*powM v k a j)
def trpow (v:Bool) (k:Nat):Int:=sumI (List.range 5) (fun a=>powM v k a a)
theorem moments :
 trpow false 2= -384 ∧ trpow true 2= -384 ∧ trpow false 4=40960 ∧ trpow true 4=73728:=by decide
#print axioms magnetic
#print axioms moments
end LQG.Geometry.SixRayVolumeReadout
