import LQG.Kinematics.PolymerWilsonPunctureCasimir
/-! A center-sensitive gauge-invariant digon need not be spin one.
The real fundamental trace is odd under the genuine central SU(2)
element −1, has Haar norm one, and carries Casimir 3/4 per puncture.
The original even-observable polynomial domain does not automatically
contain this trace: enlarge its Haar test domain explicitly. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Fund
open Lean.Grind Tetra MixedOrbit Flux
open LQG.Kinematics.Trefoil.Fiber (Mean)
open LQG.Kinematics.ClosedCarrier
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def tr (g:Spin R):R:=g.val.tr
def minusOne:Spin R:=⟨⟨-1,V.zero⟩,by dsimp [Q.norm,V.zero,V.dot];grind⟩
theorem odd (g:Spin R):tr (minusOne*g)= -tr g:=by
 change (2*((-1)*g.val.s-V.zero.dot g.val.v):R)= -(2*g.val.s)
 dsimp [V.dot,V.zero];grind
theorem even (g:Spin R):vectorChar (minusOne*g)=vectorChar g:=by
 have q:=odd g;dsimp [tr] at q;rw [is_triplet,is_triplet];dsimp [tr2];grind
inductive Test : (Spin R→R)→Prop
 | base {f}:Poly f→Test f
 | fundamental: Test (tr (R:=R))
 | sum {f k}: Test f→Test k→Test (fun z=>f z+k z)
 | scalar (a:R){f}:Test f→Test (fun z=>a*f z)
 | translated (g:Spin R){f}:Test f→Test (fun z=>f (g*z))
structure Haar (R:Type u) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] extends Mean R where
 addTest:∀{f k},Test f→Test k→I (fun z=>f z+k z)=I f+I k
 scaleTest:∀a {f},Test f→I (fun z=>a*f z)=a*I f
 moveTest:∀g {f},Test f→I (fun z=>f (g*z))=I f
theorem mean (M:Haar R):M.I tr=0:=by
 have z:=M.moveTest minusOne Test.fundamental
 have e:(fun g:Spin R=>tr (minusOne*g))=(fun g=>(-1:R)*tr g):=by funext g;rw [odd];grind
 rw [e,M.scaleTest _ Test.fundamental] at z;grind
theorem norm (M:Haar R):M.I (fun z=>tr z*tr z)=1:=fundamental_square M.toMean
theorem gauge (a b l r:Spin R):
 tr ((l*b*r⁻¹)⁻¹*(l*a*r⁻¹))=tr (b⁻¹*a):=by
 have e:(l*b*r⁻¹)⁻¹*(l*a*r⁻¹)=r*(b⁻¹*a)*r⁻¹:=by simp only [inv_mul,inv_inv,Laws.assoc,inv_left]
 rw [e];exact Q.tr_conjugate r.val (b⁻¹*a).val r.property
theorem cyclic (a b:Spin R):tr (a*b)=tr (b*a):=Q.tr_cyclic a.val b.val
theorem flip (a b:Spin R):tr (b⁻¹*a)=tr (a⁻¹*b):=by
 have h:tr ((b⁻¹*a)⁻¹)=tr (b⁻¹*a):=rfl
 rw [inv_mul,inv_inv] at h;exact h.symm
theorem reverse (a b:Spin R):tr (b⁻¹⁻¹*a⁻¹)=tr (b⁻¹*a):=by
 rw [inv_inv,cyclic,flip]
def dd (i:Axis)(t:R)(g:Spin R):R:=tr (spike i t*g)+tr (spike i (-t)*g)-2*tr g
def rate (t:R):R:=12*(den t)⁻¹
theorem one (i:Axis)(t:R)(g:Spin R):den t*dd i t g= -4*t*t*tr g:=by
 have a:=numerator i t g;have b:=numerator i (-t) g
 rw [show den (-t)=den t by unfold den;grind] at b
 dsimp [dd,tr,Q.tr];unfold den at a b ⊢;grind
theorem total (t:R)(g:Spin R):
 dd .x t g+dd .y t g+dd .z t g= -t*t*rate t*tr g:=by
 have a:=one .x t g;have b:=one .y t g;have c:=one .z t g
 have i:=den_inv t;dsimp [rate];grind
theorem quarter_error (t:R):0≤3-4*rate t ∧ 3-4*rate t≤t*t:=by
 have z:=den_inv t
 have e:den t*(3-4*rate t)=3*t*t:=by unfold rate den at z ⊢;grind
 have n:=sq t;have p:=den_pos t
 have lo:0≤3-4*rate t:=by
   by_cases y:0≤3-4*rate t
   · exact y
   · have h:=OrderedRing.mul_pos p (show 0<4*rate t-3 by grind);grind
 have m:=OrderedRing.mul_nonneg n lo;unfold den at e;grind
#print axioms mean
#print axioms norm
#print axioms total
#print axioms quarter_error
end LQG.Kinematics.PetalOrientation.WilsonReference.Fund
