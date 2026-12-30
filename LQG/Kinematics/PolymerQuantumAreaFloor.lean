import LQG.Kinematics.PolymerFourSpinFlux
import LQG.Kinematics.PolymerQuantumGeometryWeights
/-! Actual four-spin Hermitian metric and the residual norm of two
scalar bonds dressed by noncommuting pair flux Casimirs. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four
open Lean.Grind Matter Matter.Detours.Rig Window.Weyl
variable {C:Type} [CommRing C]
def sumb (f:Bool→C):C:=f false+f true
def magInner (s:Scalars C)(f g:Ket C):C:=
 sumb fun a=>sumb fun b=>sumb fun c=>sumb fun d=>s.bar (f a b c d)*g a b c d
def normSq (s:Scalars C)(u:C):C:=s.bar u*u
theorem gram (s:Scalars C)(u v x y:C):
 magInner s (ket u v) (ket x y)=4*s.bar u*x+2*s.bar u*y+2*s.bar v*x+4*s.bar v*y:=by
 dsimp [magInner,sumb,ket,A,B,epsB];simp only [s.add,s.mul,s.zero,s.one,s.neg];grind
def negate (f:Ket C)(a b c d:Bool):C:= -f a b c d
theorem negInside (s:Scalars C)(u v:C):s.bar (-u)*(-v)=s.bar u*v:=by rw [s.neg];grind
def metric (s:Scalars C):Fiber (Ket C) C where
 negative:=negate
 pair:=magInner s
 neg_pair:=by intro u v;dsimp only [magInner,negate,sumb];simp only [negInside]
def residual (s:Scalars C)(f:Ket C):C:=
 2*(magInner s (w12 f) (w12 f)+magInner s (w13 f) (w13 f))
theorem residual_exact (s:Scalars C)(u v:C):
 residual s (ket u v)=24*(normSq s u+normSq s v):=by
 unfold residual;rw [mat12,mat13,gram,gram];dsimp [normSq];simp only [s.add,s.neg];grind
/-- No geometric mean subtraction restores zero; the bounds 4 and 12
are both sharp for normalized states in the complete singlet space. -/
theorem spectral_floor (s:Scalars C)(u v:C):
 residual s (ket u v)-4*magInner s (ket u v) (ket u v)=8*normSq s (u+(-v)) ∧
 12*magInner s (ket u v) (ket u v)-residual s (ket u v)=24*normSq s (u+v):=by
 rw [residual_exact,gram];dsimp [normSq];simp only [s.add,s.neg];grind
variable {X K:Type} [DecidableEq X] [CommRing K]
variable (M:List X)(m:Motion X→Prop)
theorem turn (a:Arrow M):rev M (rev M a)=a:=by cases a;rfl
theorem turn_eq (a b:Arrow M):rev M a=b ↔ a=rev M b:=by
 constructor <;> intro h
 · rw [←h,turn]
 · rw [h,turn]
noncomputable def sourceWeights (a:Arrow M)(f:Ket C)(k:Arrow M):Ket C:=by
 classical
 exact if k=a ∨ k=rev M a then w12 f else w13 f
theorem symmetricWeights (a k:Arrow M)(f:Ket C):sourceWeights M a f (rev M k)=sourceWeights M a f k:=by
 classical
 unfold sourceWeights;rw [turn_eq,turn_eq,turn]
 by_cases p:k=a <;> by_cases q:k=rev M a <;> simp [p,q]
/-- The residual is the Gram datum of actual finite polymer dipole states
on two marked bonds, even when they share a vertex. The arbitrary
geometric-only counterterm can change only the central ket d. -/
theorem measured [DecidableEq (Basis M m K)] (s:Scalars C)(t:K)(nz:t≠0)(different:t≠ -t)
 (o:Basis M m K)(a b:Arrow M)(nd:([a,b]++[a,b].map (rev M)).Nodup)(f d:Ket C):
 let w:=sourceWeights M a f
 let p:=packet M m (metric s) t o ([a,b]++[a,b].map (rev M)) d w
 amplitude (metric s) p p=magInner s d d+residual s f:=by
 classical
 have nd':[a,b,rev M a,rev M b].Nodup:=nd
 have ha:=(List.nodup_cons.mp nd').1
 have hb:=(List.nodup_cons.mp (List.nodup_cons.mp nd').2).1
 have ne:b≠a:=fun h=>ha (by rw [←h];simp)
 have nr:b≠rev M a:=fun h=>hb (by rw [h];simp)
 change amplitude _ _ _=_
 rw [fence M m (metric s) t nz different o [a,b] _ (by intro k _;exact symmetricWeights M a k f) nd d]
 dsimp only [metric,fold,residual];simp [sourceWeights,ne,nr] <;> grind
#print axioms gram
#print axioms spectral_floor
#print axioms measured
end LQG.Kinematics.Polymer.Bond.Dressed.Four
