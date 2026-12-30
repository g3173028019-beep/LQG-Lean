import LQG.Geometry.PairedPhysicalTransfer
/-! Independently act on the two *smaller* legs. Their common diagonal
label k is measured directly; no inference from a classical polygon
is needed to transfer the 01 chart to the 23 angle. -/
namespace LQG.Geometry.PairedOppositeAngle
open Lean.Grind LQG.Geometry.FourSpinorJets LQG.Geometry.PairedSpinorLift
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.EqualSpinVolumeColumns
set_option maxHeartbeats 1750000
variable {R:Type} [CommRing R]
def other : Leg→Leg | .a=>.c | .b=>.d | .c=>.a | .d=>.b
def turn (z:Boundary R) : Boundary R:=fun l=>z (other l)
theorem invariant (z:Boundary R) : U (turn z)=U z ∧ V (turn z)=V z := by
 unfold U V bracket turn;simp only [other];grind
def spectator (z:Boundary R) (s:Bool) := detJ (tangent (turn z) .ab s) .c .d
theorem unaffected (z:Boundary R) (s:Bool) : spectator z s=jc (B0 z) := by
 cases s <;> simp [spectator,detJ,tangent,left,right,jc,jm,js,B0,bracket,turn,other,J.mk.injEq] <;> grind
def smallAct (z:Boundary R) (p:Nat) (f:Poly R) :=
 let side:=fun s=>(jm (powerJet p (spectator z s)) (jEval f (ju (turn z) .ab s) (jv (turn z) .ab s))).h
 bracket (turn z) .a .b*(side false-side true)
theorem direct (z:Boundary R) (p:Nat) (f:Poly R) : smallAct z p f=(B0 z)^p*pairAct z .ab f := by
 have h:smallAct z p f=(B0 z)^p*pairAct (turn z) .ab f := by
   unfold smallAct pairAct;simp only [unaffected,jet_rule,jc,jm,left,right];grind
 rw [h,radial_action,radial_action,(invariant z).1,(invariant z).2]
theorem actual_channel (m p k:Nat) (hk:k≤m) (z:Boundary Rat) :
 smallAct z p (packet m (P k) (m+1))=(B0 z)^p*(eig m k*eval m (P k) z) := by
 rw [direct,xlead _ _ hk]
def fourDot (m k:Nat) := (m:Rat)^2-2*eig m k
theorem half_axes : fourDot 1 0= -3 ∧ fourDot 1 1=1 := by unfold fourDot eig;grind
#print axioms actual_channel
end LQG.Geometry.PairedOppositeAngle
