import LQG.Kinematics.ALTrueTTLoopSurface
/-! The sharp TT graviton state on integral linearized U(1)^3 graph
charges retains a central surface commutator and the triad law.
This file checks the local noncancelling charge and the Weyl cocycle
in a finite real menu, including the future triad shift. -/
namespace LQG.Kinematics.TTPolymerShadow
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[CommRing R]
def diag (j t:V R):R:=j.dot j+(j.dot t)^2
section
variable [LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
theorem local_positive (j t:V R)(pos:0<j.dot j):0<diag j t:=by
 have sq:0≤(j.dot t)^2:=by
   by_cases h:0≤j.dot t
   · have a:=OrderedRing.mul_nonneg h h;grind
   · have b:0≤ -(j.dot t):=by grind
     have a:=OrderedRing.mul_nonneg b b;grind
 dsimp [diag];grind
end
structure Packet (R:Type) where
 charge:V R
 electric:V R
 phase:R
def compose (a b:Packet R):Packet R:=
 ⟨a.charge.plus b.charge,a.electric.plus b.electric,
  a.phase+b.phase+a.electric.dot b.charge⟩
theorem cocycle (a b c:Packet R):compose (compose a b) c=compose a (compose b c):=by
 cases a;cases b;cases c
 simp [compose,V.plus,V.dot] <;>grind
def actionPhase (a:Packet R)(J x:V R):R:=a.phase+a.electric.dot (J.plus x)
theorem true_shift (a b:Packet R)(J x:V R):
 actionPhase b J x+actionPhase a (b.charge.plus J) x=
 actionPhase (compose a b) J x:=by
 dsimp [actionPhase,compose,V.dot,V.plus];grind
def future (w θ σ invγ B P:R):R:=
 -invγ^2*w*θ*B+σ*P
theorem invisible_now_not_later (w θ σ invγ B P d:R):
 future w θ σ invγ (B+d) P-future w θ σ invγ B P =
 -invγ^2*w*θ*d:=by dsimp [future];grind
#print axioms local_positive
#print axioms cocycle
#print axioms true_shift
#print axioms invisible_now_not_later
end LQG.Kinematics.TTPolymerShadow

