import LQG.Kinematics.PolymerBipyramidSecantError
/-! Proper first derivative implies the sign witness for any C¹ or
analytic stabilizer, not merely some rigid or polynomial automorphisms.
The stock eps-delta input below is weaker than Fréchet differentiability:
it only requests one common sufficiently accurate secant in three rays. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer.Jet
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def cap (a:V R):R:=a.x*a.x+a.y*a.y+a.z*a.z+3
theorem component (x:R):0≤x*x ∧ box (x*x+1) x:=by
 have a:=Dressed.square x;have b:=Dressed.square (x+1);have c:=Dressed.square (x-1)
 unfold box;grind
theorem cap_bound (a:V R):0≤cap a ∧ cube (cap a) a:=by
 obtain ⟨hx,a1⟩:=component a.x;obtain ⟨hy,b1⟩:=component a.y;obtain ⟨hz,c1⟩:=component a.z
 constructor
 · dsimp [cap];grind
 · constructor <;> dsimp [box,cap] at a1 b1 c1 ⊢ <;> grind
def first_order (F:V R→V R)(a b c:V R):Prop:=
 ∀e:R,0<e→∃t:R,0<t ∧ t<1 ∧ ∃x y z:V R,
 cube e x ∧ cube e y ∧ cube e z ∧ step F .b t=scale t (add a x) ∧
 step F .c t=scale t (add b y) ∧ step F .north t=scale t (add c z)
theorem proper_witness (F:V R→V R)(a b c:V R)(detpos:0<det a b c)(jet:first_order F a b c):proper F:=by
 let d:=det a b c
 let M:=cap a+cap b+cap c
 obtain ⟨p,ca⟩:=cap_bound a;obtain ⟨q,cb⟩:=cap_bound b;obtain ⟨r,cc⟩:=cap_bound c
 have am:=cube_up ca (show cap a≤M by dsimp [M];grind)
 have bm:=cube_up cb (show cap b≤M by dsimp [M];grind)
 have cm:=cube_up cc (show cap c≤M by dsimp [M];grind)
 let L:=18*(M+1)*(M+1)
 have l0:0≤L:=by have h:=Dressed.square (M+1);dsimp [L];grind
 let d0:=d+L+1
 have dp:0<d:=detpos
 have dpos:0<d0:=by dsimp [d0];grind
 let e:=d*(d0)⁻¹
 have epos:0<e:=OrderedRing.mul_pos dp (Field.IsOrdered.inv_pos_iff.mpr dpos)
 have ed:e*d0=d:=by have inv:=Field.mul_inv_cancel (show d0≠0 by grind);dsimp [e];grind
 have small:e≤1:=by
   by_cases no:e≤1
   · exact no
   · have h:=OrderedRing.mul_pos (show 0<e-1 by grind) dpos
     dsimp [d0] at h ed;grind
 have err:L*e<d:=by
   have h:=OrderedRing.mul_pos epos (show 0<d0-L by dsimp [d0];grind);grind
 obtain ⟨t,t0,t1,x,y,z,hx,hy,hz,e1,e2,e3⟩:=jet e epos
 have v:=stable M e small a b c x y z am bm cm hx hy hz
 change -(L*e)≤det (add a x) (add b y) (add c z)-d ∧ _ at v
 have det0:0<det (add a x) (add b y) (add c z):=by grind
 refine ⟨t,t0,t1,?_⟩;rw [e1,e2,e3,det_scale];exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos t0 t0) t0) det0
/-- All allowed permutations, not all maps off the graph, are rigidly
realized. A regular map may be quite nonlinear away from its support. -/
theorem entire (F:V R→V R)(f:Site→Site)(distinct:(permList f).Nodup)(hole:absent (f .north) (f .south)=true)
 (arcs:inside F f)(a b c:V R)(hp:0<det a b c)(diff:first_order F a b c):
 ∃r k,f=image (r,k,false):=upper F f distinct hole arcs (proper_witness F a b c hp diff)
#print axioms proper_witness
#print axioms entire
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer.Jet
