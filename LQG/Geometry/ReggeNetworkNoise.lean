import LQG.Geometry.SimplexMetricSpectrum
namespace LQG.Geometry.ReggeNetworkNoise
open LQG.Geometry.SimplexMetricSpectrum
open Lean.Grind
def phaseE (i j:Nat):Nat:=phase (min i j) (max i j)
def rowGram (i j:Nat):Z:=(List.range 5).foldl (fun z k=>if k==i || k==j then z else addZ z (unit3 ((phaseE i k+3-phaseE j k)%3))) (0,0)
theorem conference:(List.range 5).all (fun i=>(List.range 5).all (fun j=>rowGram i j == (if i==j then (4,0) else (0,0))))=true:=by decide +kernel
variable {R:Type} [CommRing R]
def J (z:R×R):R×R:=(-z.2,z.1)
def refl (a z:R×R):R×R:=(a.1*z.1+a.2*z.2,a.2*z.1-a.1*z.2)
theorem anti (a z:R×R):J (refl a z)=(-(refl a (J z)).1,-(refl a (J z)).2):=by apply Prod.ext <;> simp only [J,refl] <;> grind
theorem ellipse (d a b x y:R):d*(x^2+y^2)-(a*(x^2-y^2)+2*b*x*y)=(d-a)*x^2-2*b*x*y+(d+a)*y^2:=by grind
#print axioms conference
#print axioms anti
end LQG.Geometry.ReggeNetworkNoise
