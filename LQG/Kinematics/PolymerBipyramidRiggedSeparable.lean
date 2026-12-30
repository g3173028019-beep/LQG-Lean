import LQG.Kinematics.PolymerBipyramidOrientationReference
/-! In the strictly referenced-and-averaged D3 sector, not just a
density matrix twirled before projection, every genuinely separable
state has exactly the same scalar detector response. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
open Lean.Grind Matter
variable {C:Type} [CommRing C]
def detShape (q:Q C):C:=q.aa*q.bb-q.ab*q.ba
theorem product_det (u v x y:C):detShape (tensor u v x y)=0:=by dsimp [detShape,tensor];grind
theorem det_cyclic (q:Q C)(hr:rotQ q=q):
 (q.ba-q.ab)*(q.ba-q.ab)+3*q.aa*q.aa=4*detShape q:=by
 have r:=(rot_fixed q).mp hr;dsimp [detShape];grind
theorem bar3 (s:Scalars C):s.bar (3:C)=3:=by
 have k:(3:C)=2+1:=by grind
 rw [k,s.add,bar2,s.one]
theorem equal_squared (s:Scalars C)(l h:C)(z:l*l+3*h*h=0):
 normSq s l*normSq s l=9*normSq s h*normSq s h:=by
 have hz:=congrArg s.bar z
 simp only [s.add,s.mul,s.zero,bar3] at hz
 have a:l*l= -(3*h*h):=by grind
 have b:s.bar l*s.bar l= -(3*s.bar h*s.bar h):=by grind
 calc _=(s.bar l*s.bar l)*(l*l):=by dsimp [normSq];grind
      _=_:=by rw [a,b];dsimp [normSq];grind
theorem rank_mid (s:Scalars C)(l h:C)(z:l*l+3*h*h=0):
 let p:=synth l 0 0 h
 (variance s p-132*pairInner s p p)*pairInner s p p=0:=by
 dsimp only;rw [measured_modes,spectral_norm]
 have b:=equal_squared s l h z
 dsimp [lowMass,hiMass,midMass,normSq] at b ⊢;simp only [s.zero,s.add];grind
theorem scaled2 (s:Scalars C)(q:Q C):
 variance s (timesQ 2 q)=4*variance s q ∧
 pairInner s (timesQ 2 q) (timesQ 2 q)=4*pairInner s q q:=by
 rw [moment_response,moment_response];unfold responseOp;rw [actual_matrix,actual_matrix]
 dsimp [pairInner,inner1,plusQ,timesQ];simp only [s.mul,bar2];grind
theorem only_middle (s:Scalars C)(q:Q C)(hr:rotQ q=q)(hd:detShape q=0):
 (variance s q-132*pairInner s q q)*pairInner s q q=0:=by
 have z:=det_cyclic q hr;rw [hd] at z
 have r:=rank_mid s (q.ba-q.ab) q.aa (by grind)
 dsimp only at r;rw [←complete_cyclic q hr,(scaled2 s q).1,(scaled2 s q).2] at r
 apply two_kill s;apply two_kill s;apply two_kill s;apply two_kill s;grind
/-- Nontrivial referenced product inputs really exist: opposite cyclic
eigenvectors (ω,1)⊗(ω²,1) for complex primitive cube root ω. -/
theorem chiral_product (w:C)(r:w*w+w+1=0):
 rotQ (tensor w 1 (w*w) 1)=tensor w 1 (w*w) 1:=by
 have p:w*(w*w)=1:=by
   calc w*(w*w)=1+(w-1)*(w*w+w+1):=by grind
        _=1:=by rw [r];grind
 apply (rot_fixed _).mpr;dsimp [tensor];rw [p];grind
#print axioms only_middle
#print axioms chiral_product
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial
