import LQG.Kinematics.WilsonGraphFrame
import LQG.Kinematics.ALRadialPulseAllSpins
/-! Twisted torus, actual SO(3) little group versus SU(2) lifts.
Use the two standard anticommuting pure quaternions. Their stabilizer for
strict SU(2) conjugation is the centre. Allowing the independent changes
of lift required by SO(3) gives eight quaternion lifts and four rotations.
In particular their common fixed adjoint space is zero. The all-integer-
spin invariant dimensions are a character average over the Klein four. -/
namespace LQG.Kinematics.TorusTwistCharge
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.RadialPulse (chi)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def qi:Q R:=⟨0,⟨1,0,0⟩⟩
def qj:Q R:=⟨0,⟨0,1,0⟩⟩
def qk:Q R:=⟨0,⟨0,0,1⟩⟩
def sgn (a:Bool):R:=if a then -1 else 1
def signed (a:Bool)(p:Q R):Q R:=⟨sgn a*p.s,V.scale (sgn a) p.v⟩
def comm (u v:Q R)(a:Bool):Prop:=u.prod v=signed a (v.prod u)
def choice : Bool→Bool→Q R
 | false,false=>Q.eye
 | false,true=>qi
 | true,false=>qj
 | true,true=>qk
theorem real_sign (b:R)(h:b*b=1):∃e:Bool,b=sgn e:=by
 by_cases k:b=1
 · exact ⟨false,by simpa [sgn] using k⟩
 · exact ⟨true,by dsimp [sgn];grind⟩
theorem lift_classification (u:Spin R)(a b:Bool):
 comm u.val qi a ∧ comm u.val qj b ↔ ∃e:Bool,u.val=signed e (choice a b):=by
 constructor
 · rintro ⟨h,l⟩
   have hs:=congrArg Q.s h;have hx:=congrArg (fun q:Q R=>q.v.x) h
   have hy:=congrArg (fun q:Q R=>q.v.y) h;have hz:=congrArg (fun q:Q R=>q.v.z) h
   have ls:=congrArg Q.s l;have lx:=congrArg (fun q:Q R=>q.v.x) l
   have ly:=congrArg (fun q:Q R=>q.v.y) l;have lz:=congrArg (fun q:Q R=>q.v.z) l
   have unit:=u.property
   cases a <;>cases b <;>
    dsimp [Q.prod,qi,qj,signed,sgn,V.dot,V.cross,V.plus,V.scale,Q.norm] at hs hx hy hz ls lx ly lz unit
   · obtain ⟨e,eq⟩:=real_sign (u.val.s) (by grind)
     exact ⟨e,by apply Q.ext <;>dsimp [choice,signed,Q.eye,V.scale,V.zero] <;>grind⟩
   · obtain ⟨e,eq⟩:=real_sign u.val.v.x (by grind)
     exact ⟨e,by apply Q.ext <;>dsimp [choice,signed,qi,V.scale] <;>grind⟩
   · obtain ⟨e,eq⟩:=real_sign u.val.v.y (by grind)
     exact ⟨e,by apply Q.ext <;>dsimp [choice,signed,qj,V.scale] <;>grind⟩
   · obtain ⟨e,eq⟩:=real_sign u.val.v.z (by grind)
     exact ⟨e,by apply Q.ext <;>dsimp [choice,signed,qk,V.scale] <;>grind⟩
 · rintro ⟨e,eq⟩
   dsimp [comm];rw [eq]
   cases a <;>cases b <;>constructor <;>apply Q.ext <;>
    dsimp [choice,signed,sgn,qi,qj,qk,Q.eye,Q.prod,V.dot,V.cross,V.plus,V.scale,V.zero] <;>grind
def ad (u:Q R)(v:V R):V R:=((u.prod ⟨0,v⟩).prod u.bar).v
theorem no_adjoint (v:V R)(a:ad qi v=v)(b:ad qj v=v):v=V.zero:=by
 have ax:=congrArg V.x b;have ay:=congrArg V.y a;have az:=congrArg V.z a
 apply V.ext <;>dsimp [ad,qi,qj,Q.prod,Q.bar,V.dot,V.plus,V.cross,V.scale,V.neg,V.zero] at * <;>grind
def phase:Nat→R | 0=>1 | n+1=> -phase n
def count:Nat→R | 0=>0 | n+1=>count n+1
theorem trace_at_pi (j:Nat):chi (0:R) (2*j)=phase j ∧ chi (0:R) (2*j+1)=0:=by
 induction j with
 | zero=>dsimp [chi,phase];grind
 | succ j ih=>
  have e:2*(j+1)=2*j+2:=by omega
  rw [e];constructor
  · rw [chi,phase,ih.1];grind
  · change 0*chi (0:R) (2*j+2)-chi (0:R) (2*j+1)=0
    rw [ih.2];grind
theorem trace_at_one (n:Nat):chi (2:R) n=count n+1:=by
 match n with
 | 0=>dsimp [count,chi];grind
 | 1=>dsimp [count,chi];grind
 | n+2=>simp only [chi,count];have a:=trace_at_one n;have b:=trace_at_one (n+1);dsimp only [count] at b;grind
def mult:Nat→R | 0=>1 | 1=>0 | n+2=>mult n+1
theorem twisted_rank (j:Nat):
 (chi (2:R) (2*j)+3*chi (0:R) (2*j))/4=mult j:=by
 rw [trace_at_one,(trace_at_pi j).1]
 match j with
 | 0=>dsimp [count,phase,mult];grind
 | 1=>dsimp [count,phase,mult];grind
 | j+2=>
   have ih:=twisted_rank j
   rw [trace_at_one,(trace_at_pi j).1] at ih
   have e:2*(j+2)=2*j+4:=by omega
   rw [e];simp only [count,phase,mult];grind
#print axioms lift_classification
#print axioms no_adjoint
#print axioms twisted_rank
end LQG.Kinematics.TorusTwistCharge
