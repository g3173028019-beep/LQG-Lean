import Std
namespace LQG.Geometry.WeaveSpectralEscape
-- All terms are nonnegative, with denominators cleared. The distributional
-- and cosine arguments using these moment estimates are separate analytic notes.
theorem lostWeight (m lo hi delta mur four : Int)
  (mean : lo+hi=m) (split : four*m+mur ≤ delta*lo+36*hi) :
  four*m+mur-delta*m ≤ (36-delta)*hi := by
 have q := congrArg (fun x : Int => delta*x) mean
 grind
theorem finiteDefect : (1:Rat)/216-1/384=7/3456 := by decide +kernel
theorem escapedFraction : ((4:Rat)/3)/36=1/27 := by decide +kernel
#print axioms lostWeight
#print axioms finiteDefect
end LQG.Geometry.WeaveSpectralEscape
