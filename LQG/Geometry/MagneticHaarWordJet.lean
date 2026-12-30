import LQG.Geometry.HaarTangentGeometry
/-! The true ordered SU(2) half-character with complex Pauli matrices.
At a central saddle every insertion contributes its vector to the
quadratic trace; commutators survive in the vector jet, not the trace. -/
namespace LQG.Geometry.MagneticHaarWordJet
open Lean.Grind LQG.Geometry.HaarTangentGeometry
open LQG.Geometry.CoherentGaussSupport (CSpin)
variable {R:Type} [CommRing R]
theorem extV (a b:V R) (hx:a.x=b.x) (hy:a.y=b.y) (hz:a.z=b.z):a=b:=by
 cases a;cases b;grind
def O : V R := ⟨0,0,0⟩
abbrev Q (R:Type):=R×V R
def prod (q r:Q R):Q R:=(q.1*r.1-dot q.2 r.2, minus (plus (times q.1 r.2) (times r.1 q.2)) (cross q.2 r.2))
theorem actual (q r:Q R) (z:CSpin R):
 haarAction q.1 q.2 (haarAction r.1 r.2 z)=haarAction (prod q r).1 (prod q r).2 z:=by
 funext b;cases b <;> apply Prod.ext <;> simp [prod,haarAction,pauli,dot,cross,minus,plus,times,cadd,cmul,cscale] <;> grind
structure Jet (R:Type) where
 a:R
 v:V R
 w:V R
def idJ:Jet R:=⟨0,O,O⟩
def mul (x y:Jet R):Jet R:=⟨x.a+y.a-dot x.v y.v,plus x.v y.v,minus (plus x.w y.w) (cross x.v y.v)⟩
def atT (t:R) (x:Jet R):Q R:=(1+t^2*x.a,plus (times t x.v) (times (t^2) x.w))
theorem true_scalar (x y:Jet R) (t:R):
 (prod (atT t x) (atT t y)).1=(atT t (mul x y)).1+
 t^3*(-dot x.v y.w-dot x.w y.v+t*(x.a*y.a-dot x.w y.w)):=by
 simp only [prod,atT,mul,times,plus,dot];grind
def cubic (x y:Jet R):V R:=minus (plus (times x.a y.v) (times y.a x.v)) (plus (cross x.v y.w) (cross x.w y.v))
def quartic (x y:Jet R):V R:=minus (plus (times x.a y.w) (times y.a x.w)) (cross x.w y.w)
theorem true_vector (x y:Jet R) (t:R):
 (prod (atT t x) (atT t y)).2=plus (atT t (mul x y)).2 (plus (times (t^3) (cubic x y)) (times (t^4) (quartic x y))):=by
 apply extV <;> simp only [prod,atT,mul,cubic,quartic,times,plus,minus,cross] <;> grind
def OnShell (x:Jet R):Prop:=2*x.a+norm x.v=0
theorem unit_mul {x y:Jet R} (hx:OnShell x) (hy:OnShell y):OnShell (mul x y):=by
 simp only [OnShell,norm,dot,mul,plus] at *;grind
def word:List (Jet R)→Jet R | []=>idJ | x::l=>mul x (word l)
def vectors:List (Jet R)→V R | []=>O | x::l=>plus x.v (vectors l)
theorem word_char (l:List (Jet R)) (hh:∀x,x∈l→OnShell x):
 2*(word l).a= -norm (vectors l) ∧ (word l).v=vectors l:=by
 induction l with
 | nil=>simp [word,vectors,idJ,O,norm,dot];grind
 | cons a l ih=>
   have ha:=hh a (.head _)
   have e:=ih (fun x hx=>hh x (.tail _ hx))
   have u:OnShell (word l):=by unfold OnShell;rw [e.2];grind
   have b:=unit_mul ha u;change 2*(mul a (word l)).a= -norm (plus a.v (vectors l)) ∧ _;unfold OnShell at b
   simp only [mul,e.2] at b ⊢;constructor;grind; simp only [word,mul,vectors,e.2]
#print axioms actual
#print axioms word_char
end LQG.Geometry.MagneticHaarWordJet
