import LQG.Canonical.VarNestedALVolume
import LQG.Canonical.VarMeasuredBracket
/-! A genuine *anisotropic* four-valent graph with every unit tangent
rational in the flat normal chart. Unlike the regular tetrahedron the
SUM of unit tangents is nonzero. Thus an affine habitat gradient does
not hide a mismatch between the moved and unmoved inverse volumes. -/
namespace LQG.Canonical.VarReadout.ALSource
open Lean.Grind Std Reg Cofactor
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def rays (u:R):Ray→V R
| .a=>⟨1,0,0⟩ | .b=>⟨0,1,0⟩ | .c=>⟨0,0,1⟩ | .d=>⟨-u,-2*u,-2*u⟩
def bary :Ray→R | .a=>1 | .b=>2 | .c=>2 | .d=>3
def frame(u:R):Frame R:=⟨rays u,bary,1,3⟩
theorem parent (u:R)(norm:3*u=1):Geom (frame u):=by
  refine ⟨?_,?_,?_⟩
  · have sq:=congrArg (fun x:R=>x^2) norm
    intro j;cases j <;>dsimp only [frame,rays,dot] <;>grind
  · intro k hk;rcases hk with h|h|h <;>subst k <;>dsimp only [frame,rays,four,bary] <;>grind
  · intro k;cases k <;>dsimp only [frame,rays,minor,triple] <;>grind
theorem numerator (u:R)(norm:3*u=1):3*four (fun j=>(rays u j).x)=2:=by
  dsimp [four,rays];grind
theorem parent_signed (u:R)(norm:3*u=1):four (fun i=>orient (minor (rays u) i))= -4:=by
  have up:0<u:=by grind
  have rows(i:Ray):minor (rays u) i<0:=by cases i <;>dsimp only [minor,rays,triple] <;>grind
  have p(i:Ray):orient (minor (rays u) i)=(-1:R):=by unfold orient;split <;>first |have r:=rows i;grind |split <;>have r:=rows i <;>grind
  unfold four;simp only [p];grind

/-- Any prescribed first or subsequent axis is a real, regular child
of the *same* unbalanced-unit parent, not a hypothetical spin stencil. -/
theorem actual (S:Roots R)(u:R)(norm:3*u=1)(axes:Nat→Ray)(n:Nat):
   ∃G:Frame R,Trace (frame u) axes n G ∧ (four (fun j=>orient (minor G.rays j)))^2=4:=by
  have seed(j): (frame u).m≤(frame u).coef j ∧ (frame u).coef j≤(frame u).K:=by
    cases j <;>dsimp only [frame,bary] <;>grind
  obtain ⟨G,T,_,_,mag⟩:=realizable S (frame u) (parent u norm) (by change (0:R)<1;grind) seed axes n
  exact ⟨G,T,mag⟩

/-- For the projected cone, df on the new normalized ray reads
t*(p+s*(q-c*p)). Directional error is O(s), without choosing an
orthogonal frame that depends on the smearing covector. -/
theorem projected_slope (s K c l t p q:R)(sp:0≤s)(kp:0≤K)(cb:box c 1)(lp:0<l)
   (shape:l^2=1+s^2*(1-c^2))(unit:l*t=1)(pb:box p K)(qb:box q K):
   box (t*(p+s*(q-c*p))-p) (4*K*s):=by
  have ll:=projected_norm s c l sp cb (Std.le_of_lt lp) shape
  have qsq:0≤s^2:=OrderedRing.sq_nonneg
  have p1:=OrderedRing.mul_nonneg (show 0≤1-c by exact (by have a:=cb.2;grind)) (show 0≤1+c by have a:=cb.1;grind)
  have z:=OrderedRing.mul_nonneg qsq (show 0≤1-c^2 by grind)
  have lo:1≤l:=by
    apply Classical.byContradiction;intro b;have y:=OrderedRing.mul_pos (show 0<1-l by grind) (show 0<1+l by grind);grind
  have tp:0≤t:=by
    apply Classical.byContradiction;intro bad;have x:=OrderedRing.mul_nonneg (Std.le_of_lt lp) (show 0≤-t by grind);grind
  have hi:=OrderedRing.mul_nonneg (show 0≤l-1 by grind) tp
  have tb:box t 1:=by unfold box;grind
  have dl:box (1-l) s:=by unfold box at *;grind
  have a:=mulBox (mulBox tb dl) pb
  have c1:=mulBox cb pb
  have u:box (q-c*p) (2*K):=by unfold box at *;grind
  have v:=mulBox (mulBox tb (show box s s by unfold box;grind)) u
  have both:=addBox a v;have id:=congrArg (fun z:R=>z*p) unit
  have ks:=OrderedRing.mul_nonneg kp sp;unfold box at *;grind
#print axioms actual
#print axioms projected_slope
end LQG.Canonical.VarReadout.ALSource
