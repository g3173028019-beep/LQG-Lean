import LQG.Kinematics.PolymerBipyramidStabilizerTable
/-! A proper map has *some actual positive microtetrahedron* based at A.
If it preserves the nine edge segments, their secants already exclude
all six improper permutations, even for a nonlinear spatial map. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer
open Lean.Grind Tetra
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def ray (p:Site)(t:R):V R:=add (vertex .a) (scale t (minusV (vertex p) (vertex .a)))
def step (F:V R→V R)(p:Site)(t:R):V R:=minusV (F (ray p t)) (F (vertex .a))
def tgt (f:Site→Site)(p:Site):V R:=minusV (vertex (f p)) (vertex (f .a))
def inside (F:V R→V R)(f:Site→Site):Prop:=
 ∀p∈[Site.b,.c,.north],∀t:R,0<t→t<1→∃a:R,0≤a ∧ step F p t=scale a (tgt f p)
def proper (F:V R→V R):Prop:=∃t:R,0<t ∧ t<1 ∧ 0<det (step F .b t) (step F .c t) (step F .north t)
theorem det_scale (a b c:R)(u v w:V R):
 det (scale a u) (scale b v) (scale c w)=a*b*c*det u v w:=by dsimp [scale,det,dot,cross];grind
theorem upper (F:V R→V R)(f:Site→Site)(distinct:(permList f).Nodup)(hole:absent (f .north) (f .south)=true)
 (arcs:inside F f)(h:proper F):∃r b,f=image (r,b,false):=by
 obtain ⟨w,eq⟩:=full_incidence f distinct hole
 obtain ⟨r,b,z⟩:=w;cases z with
 | false=>exact ⟨r,b,eq⟩
 | true=>
   obtain ⟨t,t0,t1,D⟩:=h
   obtain ⟨a,ha,ea⟩:=arcs .b (by decide) t t0 t1
   obtain ⟨c,hc,ec⟩:=arcs .c (by decide) t t0 t1
   obtain ⟨n,hn,en⟩:=arcs .north (by decide) t t0 t1
   rw [ea,ec,en,det_scale] at D
   change 0<a*c*n*tri f at D
   have p:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hc) hn
   rw [eq,actual_sign] at D;dsimp at D;grind
#print axioms upper
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer
