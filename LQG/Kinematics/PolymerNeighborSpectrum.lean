import LQG.Kinematics.PolymerNeighborCommonBonds
/-! Complete neighbor-response phase spectrum. Exact after the three
shared dipoles have been added coherently in the actual graph norm. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open Lean.Grind Matter Matter.Detours.Rig
variable {C:Type} [CommRing C]
def responseOp (p:Q C):Q C:=plusQ (timesQ 120 p) (timesQ 4 (corr p))
theorem moment_response (s:Scalars C)(p:Q C):variance s p=pairInner s p (responseOp p):=by
 dsimp [variance,nine,fold,weights,responseOp,plusQ,timesQ,corr,lAct,rAct,transQ,channels,pairInner,inner1]
 simp only [s.add,s.neg];grind
/-- A nonorthogonal pair of mid-eigenvectors is kept; its Hermitian
Gram is recomputed instead of summing raw basis probabilities. -/
def synth (l m n h:C):Q C:=⟨-m+-n+h+h,-l+m+-h,l+m+-h,n+h+h⟩
theorem full (p:Q C):
 synth (-3*p.ab+3*p.ba) (2*p.aa+4*p.ab+4*p.ba+2*p.bb)
  (-4*p.aa-2*p.ab-2*p.ba+2*p.bb) (2*p.aa+p.ab+p.ba+2*p.bb)=timesQ 6 p:=by
 apply Q.ext <;> dsimp [synth,timesQ] <;> grind
theorem eigen (l m n h:C):
 responseOp (synth l m n h)=synth (84*l) (132*m) (132*n) (180*h):=by
 unfold responseOp;rw [actual_matrix];apply Q.ext <;> dsimp [synth,plusQ,timesQ] <;> grind
def lowMass (s:Scalars C)(l:C):C:=24*normSq s l
def midMass (s:Scalars C)(m n:C):C:=12*(normSq s m+normSq s n+normSq s (m+n))
def hiMass (s:Scalars C)(h:C):C:=72*normSq s h
theorem spectral_norm (s:Scalars C)(l m n h:C):
 pairInner s (synth l m n h) (synth l m n h)=lowMass s l+midMass s m n+hiMass s h:=by
 dsimp [synth,pairInner,inner1,lowMass,midMass,hiMass,normSq];simp only [s.add,s.neg];grind
theorem measured_modes (s:Scalars C)(l m n h:C):
 variance s (synth l m n h)=84*lowMass s l+132*midMass s m n+180*hiMass s h:=by
 rw [moment_response,eigen];dsimp [synth,pairInner,inner1,lowMass,midMass,hiMass,normSq]
 simp only [s.add,s.neg];grind
#print axioms moment_response
#print axioms full
#print axioms eigen
#print axioms measured_modes
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
