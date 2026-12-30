import Std
/-! Operator factorization behind the unsigned grasp on one half-spin
and two independent arbitrary spins. The input operators DO NOT
commute. Additive and scalar maps are checked as maps of wavefunctions. -/
namespace LQG.Geometry.CliffordGraspPolynomial
open Lean.Grind
variable {X R:Type} [CommRing R]
abbrev W (X R:Type):=X→R
def sc (c:R) (f:W X R):W X R:=fun x=>c*f x
def add (f g:W X R):W X R:=fun x=>f x+g x
def sub (f g:W X R):W X R:=fun x=>f x-g x
structure Op (X R:Type) [CommRing R] where
 run:W X R→W X R
 lin:∀(c d:R) (f g:W X R),run (fun x=>c*f x+d*g x)=fun x=>c*run f x+d*run g x
theorem plus (u:Op X R) (f g:W X R):u.run (add f g)=add (u.run f) (u.run g):=by
 have e:add f g=fun x=>1*f x+1*g x:=by funext x;unfold add;grind
 rw [e,u.lin];funext x;unfold add;grind
theorem minus (u:Op X R) (f g:W X R):u.run (sub f g)=sub (u.run f) (u.run g):=by
 have e:sub f g=fun x=>1*f x+(-1)*g x:=by funext x;unfold sub;grind
 rw [e,u.lin];funext x;unfold sub;grind
theorem scale (u:Op X R) (c:R) (f:W X R):u.run (sc c f)=sc c (u.run f):=by
 have e:sc c f=fun x=>c*f x+0*f x:=by funext x;unfold sc;grind
 rw [e,u.lin];funext x;unfold sc;grind
def br (u v:Op X R) (f:W X R):W X R:=sub (u.run (v.run f)) (v.run (u.run f))
def anti (u v:Op X R) (f:W X R):W X R:=add (u.run (v.run f)) (v.run (u.run f))
def tsum (u v:Op X R) (f:W X R):W X R:=add (u.run f) (v.run f)
def gram (u v:Op X R) (f:W X R):W X R:=tsum u v (tsum u v f)
theorem first (u v:Op X R) (a b:R) (hu:∀f,u.run (u.run f)=sc (a^2) f) (hv:∀f,v.run (v.run f)=sc (b^2) f) (f:W X R):
 gram u v f=add (sc (a^2+b^2) f) (anti u v f):=by
 funext x;simp only [gram,tsum,plus,hu,hv,anti,add,sc];grind
theorem second (u v:Op X R) (a b:R) (hu:∀f,u.run (u.run f)=sc (a^2) f) (hv:∀f,v.run (v.run f)=sc (b^2) f) (f:W X R):
 sub (anti u v (anti u v f)) (br u v (br u v f))=sc (4*a^2*b^2) f:=by
 funext x;simp only [anti,br,plus,minus,hu,hv,scale,sc,sub,add];grind
theorem factored (u v:Op X R) (a b:R) (hu:∀f,u.run (u.run f)=sc (a^2) f) (hv:∀f,v.run (v.run f)=sc (b^2) f) (f:W X R):
 let H:=gram u v
 let w:=sub (H f) (sc ((a-b)^2) f)
 sub (sc ((a+b)^2) w) (H w)=sc (-1) (br u v (br u v f)):=by
 dsimp only
 funext x
 have h:=congrFun (second u v a b hu hv f) x
 simp only [sub,sc] at h
 simp only [first u v a b hu hv,anti,plus,minus,scale,add,sub,sc] at *
 grind
#print axioms factored
end LQG.Geometry.CliffordGraspPolynomial
