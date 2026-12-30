import LQG.Kinematics.PolymerFundamentalWilsonReference
/-! Two references that differ on one private analytic subarc. Their
normalized overlap is an actual two-copy AL pairing, not a nominal
bit probability. Moving one edge makes its two Haar coordinates
independent; all shared spectator data remain fixed before this step. -/
namespace LQG.Kinematics.PetalOrientation.WilsonReference.Copy
open Lean.Grind MixedOrbit Tetra
open Fund (Haar Test)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Choice | spinor | adjoint deriving DecidableEq
def mode:Choice→Spin R→R | .spinor=>Fund.tr | .adjoint=>vectorChar
theorem test_mode (j:Choice):Test (mode (R:=R) j):=by
 cases j
 · exact .fundamental
 · exact .base chi_poly
theorem test_square (j:Choice):Poly (fun x:Spin R=>mode j x*mode j x):=by
 cases j
 · exact poly_trace
 · exact chi_poly.mul chi_poly
theorem mean (M:Haar R)(j:Choice)(u:Spin R):M.I (fun x=>mode j (u*x))=0:=by
 rw [M.moveTest _ (test_mode _)]
 cases j
 · exact Fund.mean M
 · exact haar_zero M.toMean
theorem normal (M:Haar R)(j:Choice)(u:Spin R):
 M.I (fun x=>mode j (u*x)*mode j (u*x))=1:=by
 rw [M.shift (test_square j)]
 cases j
 · exact Fund.norm M
 · exact unit_triplet M.toMean
def state (j:Choice)(u:Spin R)(a b:R)(x:Spin R):R:=a+b*mode j (u*x)
theorem shared (M:Haar R)(j:Choice)(u:Spin R)(a b c d:R):
 M.I (fun x=>state j u a b x*state j u c d x)=a*c+b*d:=by
 let h:=fun x:Spin R=>mode j (u*x)
 have test:Test h:=.translated u (test_mode _)
 have normTest:Test (fun x=>h x*h x):=.base (Poly.left u (test_square _))
 have eq:(fun x=>state j u a b x*state j u c d x)=
     (fun x=>(a*c+(a*d+b*c)*h x)+(b*d)*(h x*h x)):=by
  funext x;dsimp [state,h];grind
 rw [eq,M.addTest (.sum (.base (.constant _)) (.scalar _ test)) (.scalar _ normTest),
     M.addTest (.base (.constant _)) (.scalar _ test),M.norm,M.scaleTest _ test,M.scaleTest _ normTest]
 dsimp only [h];rw [mean,normal];grind
theorem single (M:Haar R)(j:Choice)(u:Spin R)(a b c:R):
 M.I (fun x=>c*state j u a b x)=c*a:=by
 let h:=fun x:Spin R=>mode j (u*x)
 have test:Test h:=.translated u (test_mode _)
 have eq:(fun x=>c*state j u a b x)=(fun x=>c*a+(c*b)*h x):=by funext;dsimp [state,h];grind
 rw [eq,M.addTest (.base (.constant _)) (.scalar _ test),M.norm,M.scaleTest _ test];dsimp [h];rw [mean];grind
theorem independent (M:Haar R)(j k:Choice)(u v:Spin R)(a b c d:R):
 M.I (fun x=>M.I (fun y=>state j u a b x*state k v c d y))=a*c:=by
 simp only [single]
 have eq:(fun x=>state j u a b x*c)=(fun x=>c*state j u a b x):=by funext;grind
 rw [eq,single];grind
structure Z (R:Type u) where
 re:R
 im:R
 deriving DecidableEq
def coefNorm (z:Z R):R:=z.re*z.re+z.im*z.im
def same (M:Haar R)(j:Choice)(u:Spin R)(a b:Z R):R:=
 M.I (fun x=>state j u a.re b.re x*state j u a.re b.re x)+
 M.I (fun x=>state j u a.im b.im x*state j u a.im b.im x)
def replaced (M:Haar R)(j:Choice)(u v:Spin R)(a b:Z R):Z R:=
 let cross (i k d e:R):=M.I (fun x=>M.I (fun y=>state j u i k x*state j v d e y))
 ⟨cross a.re b.re a.re b.re+cross a.im b.im a.im b.im,
   cross a.re b.re a.im b.im-cross a.im b.im a.re b.re⟩
theorem measured (M:Haar R)(j:Choice)(u v:Spin R)(a b:Z R):
 same M j u a b=coefNorm a+coefNorm b ∧ replaced M j u v a b=⟨coefNorm a,0⟩:=by
 dsimp [same,replaced,coefNorm];rw [shared,shared];simp only [independent];constructor
 · grind
 · congr 1 <;> grind
#print axioms shared
#print axioms independent
#print axioms measured
end LQG.Kinematics.PetalOrientation.WilsonReference.Copy
