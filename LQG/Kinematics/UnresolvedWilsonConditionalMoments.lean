import LQG.Kinematics.UnresolvedWilsonTwirlRotors
/-! Exact conditional Wilson mean/variance for one unresolved insertion.
Hold the product m=xy fixed and vary the hidden first segment x. Its
observable becomes tr(x k x⁻¹ m). No integration law for this function
is postulated: a twelve-rotation identity gives both moments for any
normalized left-invariant average on the displayed polynomial cylinders.
For actual Haar, x is the independent fiber in (x,y) ↔ (x,xy). -/
namespace LQG.Kinematics.PetalOrientation.Tetra
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
def probe (k m x:Spin R):R:=((x.val.move k.val).prod m.val).tr
def midpoint (k m:Spin R):R:=2*k.val.s*m.val.s
def squared (k m x:Spin R):R:=(probe k m x-midpoint k m)*(probe k m x-midpoint k m)
def hrot (h:R) (unit:2*h=1) (s:Sign) (p:Phase):Spin R:=⟨lift h s p,lifts_unit h unit s p⟩
theorem probe_rot (h:R) (unit:2*h=1) (k m x:Spin R) (s:Sign) (p:Phase):
    probe k m (hrot h unit s p*x)=midpoint k m-2*(signV s (cyclicV p (x.val.act k.val.v))).dot m.val.v:=by
  change 2*((((hrot h unit s p*x:Spin R).val.move k.val).s*m.val.s)-
    (((hrot h unit s p*x:Spin R).val.move k.val).v.dot m.val.v))=_
  rw [Q.move_scalar _ _ (hrot h unit s p*x:Spin R).property,Q.move_vector]
  change 2*(k.val.s*m.val.s-(((lift h s p).prod x.val).act k.val.v).dot m.val.v)=_
  rw [Q.act_prod,lifts_action _ unit];unfold midpoint;grind

theorem twirl_probe (h:R) (unit:2*h=1) (k m x:Spin R):
    sum12 (fun s p=>probe k m (hrot h unit s p*x))=12*midpoint k m:=by
  simp only [probe_rot];exact first .. 
theorem twirl_squared (h:R) (unit:2*h=1) (k m x:Spin R):
    sum12 (fun s p=>squared k m (hrot h unit s p*x))=(4-k.val.tr*k.val.tr)*(4-m.val.tr*m.val.tr):=by
  let v:=x.val.act k.val.v
  have pt (s:Sign) (p:Phase):squared k m (hrot h unit s p*x)=
      (2*(signV s (cyclicV p v)).dot m.val.v)*(2*(signV s (cyclicV p v)).dot m.val.v):=by
    rw [squared,probe_rot];unfold v;grind
  rw [show (fun s p=>squared k m (hrot h unit s p*x))=(fun s p=>(2*(signV s (cyclicV p v)).dot m.val.v)*(2*(signV s (cyclicV p v)).dot m.val.v)) from funext (fun s=>funext (pt s)),centered]
  have vv:v.dot v=k.val.v.dot k.val.v:=Q.act_dot _ x.property _ _
  have kn:=k.property;have mn:=m.property;dsimp only [Q.norm] at kn mn
  rw [vv];dsimp only [Q.tr];grind

/-- These operations generate continuous compact-group test functions;
left invariance or additivity is required only on this domain, never
on all subsets of a non-discrete group. -/
inductive Poly : (Spin R→R)→Prop
  | constant (a:R):Poly (fun _=>a)
  | observe (k m:Spin R):Poly (probe k m)
  | add {f g:Spin R→R}:Poly f→Poly g→Poly (fun x=>f x+g x)
  | sub {f g:Spin R→R}:Poly f→Poly g→Poly (fun x=>f x-g x)
  | mul {f g:Spin R→R}:Poly f→Poly g→Poly (fun x=>f x*g x)
  | left (k:Spin R) {f:Spin R→R}:Poly f→Poly (fun x=>f (k*x))
structure Average (R:Type u) [Lean.Grind.CommRing R] where
  I:(Spin R→R)→R
  norm:∀a,I (fun _=>a)=a
  plus:∀{f g},Poly f→Poly g→I (fun x=>f x+g x)=I f+I g
  shift:∀{f},Poly f→∀k:Spin R,I (fun x=>f (k*x))=I f
namespace Average
variable (mu:Average R)
theorem finite4 {f:Sign→Spin R→R} (pol:∀s,Poly (f s)):
    mu.I (fun x=>sum4 (fun s=>f s x))=sum4 (fun s=>mu.I (f s)):=by
  unfold sum4;rw [mu.plus (((pol .id).add (pol .i)).add (pol .j)) (pol .k),
    mu.plus ((pol .id).add (pol .i)) (pol .j),mu.plus (pol .id) (pol .i)]
theorem pol4 {f:Sign→Spin R→R} (pol:∀s,Poly (f s)):Poly (fun x=>sum4 (fun s=>f s x)):=
  (((pol .id).add (pol .i)).add (pol .j)).add (pol .k)
theorem invariant12 (h:R) (unit:2*h=1) {f:Spin R→R} (pol:Poly f):
    mu.I (fun x=>sum12 (fun s p=>f (hrot h unit s p*x)))=12*mu.I f:=by
  let v:=fun p x=>sum4 (fun s=>f (hrot h unit s p*x))
  have polyv (p:Phase):Poly (v p):=pol4 (fun s=>Poly.left _ pol)
  have eq (p:Phase): mu.I (v p)=4*mu.I f:=by
    rw [show mu.I (v p)=sum4 (fun s=>mu.I (fun x=>f (hrot h unit s p*x))) from mu.finite4 (fun s=>Poly.left _ pol)]
    simp only [mu.shift pol,sum4];grind
  change mu.I (fun x=>(v .id x+v .forward x)+v .backward x)=_
  rw [mu.plus ((polyv .id).add (polyv .forward)) (polyv .backward),
    mu.plus (polyv .id) (polyv .forward),eq,eq,eq];grind

theorem expectation (h:R) (unit:2*h=1) (k m:Spin R):
    12*mu.I (probe k m)=12*midpoint k m:=by
  rw [←mu.invariant12 h unit (Poly.observe k m)]
  simp only [twirl_probe,mu.norm]
theorem conditional_spread (h:R) (unit:2*h=1) (k m:Spin R):
    12*mu.I (squared k m)=(4-k.val.tr*k.val.tr)*(4-m.val.tr*m.val.tr):=by
  have diff:Poly (fun x=>probe k m x-midpoint k m):=(Poly.observe k m).sub (.constant _)
  have sq:Poly (squared k m):=diff.mul diff
  rw [←mu.invariant12 h unit sq]
  simp only [twirl_squared,mu.norm]
end Average
#print axioms twirl_squared
#print axioms Average.expectation
#print axioms Average.conditional_spread
end LQG.Kinematics.PetalOrientation.Tetra
