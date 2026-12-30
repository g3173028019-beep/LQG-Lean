import LQG.Geometry.AuxiliaryVectorSymbol
import LQG.Geometry.FourSpinLabelGap
/-! The generic two-pair crossing amplitude in factorial magnetic
normalization is exactly the two-Heron-triangle link. This verifies the
sensitive dimension and spin factors independently of a 6j table. -/
namespace LQG.Geometry.FockFourFaceBond
open Lean.Grind Std
open LQG.Geometry.SchwingerHighestNorm (norm2 neighbor_ratio genuine_positive)
open LQG.Geometry.HeronReducedFlux (triangle)
open LQG.Geometry.FourSpinLabelGap (half half_id)
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.LegendreSchwingerChart (cancel)

def leftJ (a r:Nat):Rat:=half (a+r+1)
def nextK (a b:Nat):Rat:=half (a+b)+1
def strength (a b r:Nat):Rat:=
 ((r:Rat)+1)*((a:Rat)+1)*((b:Rat)+1)*((a:Rat)+(b:Rat)+(r:Rat)+3)

theorem triangle_actual (a b r:Nat):
 triangle (leftJ a r) (leftJ b r) (nextK a b)=strength a b r := by
 have A:=half_id (a+r+1);have B:=half_id (b+r+1);have k:=half_id (a+b)
 simp only [Semiring.natCast_succ,Semiring.natCast_add] at A B k
 let i:=leftJ a r;let l:=leftJ b r;let t:=nextK a b
 have e:2*i=(a:Rat)+(r:Rat)+1:=A
 have f:2*l=(b:Rat)+(r:Rat)+1:=B
 have g:2*t=(a:Rat)+(b:Rat)+2:=by dsimp [t,nextK];grind
 change triangle i l t=_
 have t1:i+l+1-t=(r:Rat)+1:=by grind
 have t2:i+l+1+t=(a:Rat)+(b:Rat)+(r:Rat)+3:=by grind
 have t3:t+i-l=(a:Rat)+1:=by grind
 have t4:t-i+l=(b:Rat)+1:=by grind
 unfold triangle strength
 calc _=(i+l+1-t)*(i+l+1+t)*(t+i-l)*(t-i+l):=by grind
      _=_:=by rw [t1,t2,t3,t4];grind

/-- Ratio of physical norms of the two raw singlets under the scalar
map. The (d+1) factor counts equiprobable invariant-pair magnetic terms.
The factor (d+2)^2 is [4(k+1)]² / 4, from the commutator and dot. -/
def oldWeight (a b c f r s:Nat):Rat:=
 ((a:Rat)+(b:Rat)+1)*norm2 a b (r+1)*norm2 c f (s+1)
def nextWeight (a b c f r s:Nat):Rat:=
 ((a:Rat)+(b:Rat)+3)*norm2 (a+1) (b+1) r*norm2 (c+1) (f+1) s
def magneticLink (a b c f r s:Nat):Rat:=
 (((a:Rat)+(b:Rat)+2)^2*((r:Rat)+1)^2*((s:Rat)+1)^2*nextWeight a b c f r s)/oldWeight a b c f r s

theorem fock_heron (a b c f r s:Nat) (cut:a+b=c+f):
 (4*(nextK a b)^2-1)*magneticLink a b c f r s=
 triangle (leftJ a r) (leftJ b r) (nextK a b)*triangle (leftJ c s) (leftJ f s) (nextK a b) := by
 let d:Rat:=(a:Rat)+(b:Rat)
 have h:=congrArg (fun n:Nat=>(n:Rat)) cut
 simp only [Semiring.natCast_add] at h
 have hd:(c:Rat)+(f:Rat)=d:=h.symm
 have k_eq:nextK a b=nextK c f:=by unfold nextK;rw [cut]
 have kp:=half_id (a+b);rw [Semiring.natCast_add] at kp
 have kk:2*nextK a b=d+2:=by unfold nextK;dsimp [d];grind
 let U:=norm2 (a+1) (b+1) r;let V:=norm2 (c+1) (f+1) s
 let O:=norm2 a b (r+1);let T:=norm2 c f (s+1)
 let R0:Rat:=(r:Rat)+1;let S0:Rat:=(s:Rat)+1
 have H1:=neighbor_ratio a b r;have H2:=neighbor_ratio c f s
 dsimp only at H1 H2;rw [hd] at H2
 change R0*(d+2)*(d+3)*U=((a:Rat)+1)*((b:Rat)+1)*(d+(r:Rat)+3)*O at H1
 change S0*(d+2)*(d+3)*V=((c:Rat)+1)*((f:Rat)+1)*(d+(s:Rat)+3)*T at H2
 have dz:0≤d:=by dsimp [d];have a0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=a);have b0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=b);grind
 have dp:0<(d+1)*O*T:=OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (genuine_positive _ _ _)) (genuine_positive _ _ _)
 let m:=magneticLink a b c f r s
 have M:(d+1)*O*T*m=(d+2)^2*R0^2*S0^2*((d+3)*U*V):=divide _ _ (by grind)
 have D:4*nextK a b^2-1=(d+1)*(d+3):=by
   have e:=congrArg (fun x:Rat=>x^2) kk;grind
 rw [triangle_actual,k_eq,triangle_actual,←k_eq,D]
 change (d+1)*(d+3)*m=strength a b r*strength c f s
 apply cancel _ _ ((d+1)*O*T) (by grind)
 have factor1:R0*((a:Rat)+1)*((b:Rat)+1)*(d+(r:Rat)+3)=strength a b r:=rfl
 have factor2:S0*((c:Rat)+1)*((f:Rat)+1)*(d+(s:Rat)+3)=strength c f s:=by unfold strength;rw [hd]
 let g:Rat:=((a:Rat)+1)*((b:Rat)+1)*(d+(r:Rat)+3)
 let h':Rat:=((c:Rat)+1)*((f:Rat)+1)*(d+(s:Rat)+3)
 have sg:strength a b r=R0*g:=by rw [←factor1];dsimp [g];simp only [Semiring.mul_assoc]
 have sh:strength c f s=S0*h':=by rw [←factor2];dsimp [h'];simp only [Semiring.mul_assoc]
 have reord (d' r' s' g' j' o' t':Rat):
  d'*r'*s'*((g'*o')*(j'*t'))=d'*o'*t'*((r'*g')*(s'*j')):=by grind
 calc _=(d+1)*(d+3)*((d+1)*O*T*m):=by grind
      _=(d+1)*R0*S0*((R0*(d+2)*(d+3)*U)*(S0*(d+2)*(d+3)*V)):=by rw [M];grind
      _=(d+1)*O*T*(strength a b r*strength c f s):=by rw [H1,H2,sg,sh];exact reord (d+1) R0 S0 g h' O T
#print axioms triangle_actual
#print axioms fock_heron
end LQG.Geometry.FockFourFaceBond
