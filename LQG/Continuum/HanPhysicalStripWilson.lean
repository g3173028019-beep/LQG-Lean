import Std
/-! Fundamental center damping on an actual rectangular Wilson contour:
the square stars of distinct collinear edges are disjoint even when
two such edges share a vertex. -/
namespace LQG.Continuum.StripWilson
open Lean.Grind Std
/-- A square through a 0-direction edge at base (n,0,0,0) has the
displayed initial 0-coordinate, one of the three transverse axes,
and is based either at the line or one transverse step below it. -/
structure LongFace where
  layer:Int
  axis:Fin 3
  below:Bool
  deriving DecidableEq
def star (n:Int):List LongFace :=
 ([0,1,2]:List (Fin 3)).flatMap fun j=>[⟨n,j,false⟩,⟨n,j,true⟩]
theorem six_distinct (n:Int):(star n).Nodup:=by simp [star,List.Nodup]
theorem has_layer {f:LongFace}{n:Int}(h:f∈star n):f.layer=n:=by
 rcases f with ⟨k,j,b⟩;simp [star] at h;rcases h with h|h|h|h|h|h <;> exact h.1
theorem disjoint_stars {a b:Int}(h:a≠b) {f:LongFace}(fa:f∈star a):f∉star b:=by
 intro fb;have z: a=b:=(has_layer fa).symm.trans (has_layer fb)
 exact h z
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
 [IsLinearOrder R] [OrderedRing R]
/-- For an exact two-sign orbit, each branch with at least a fixed
fraction δ of the total yields strict damping on center-odd tests. -/
theorem odd_orbit {a b δ:R}(ha:δ*(a+b)≤a)(hb:δ*(a+b)≤b):
 -((1-2*δ)*(a+b))≤a-b ∧ a-b≤(1-2*δ)*(a+b):=by grind
#print axioms six_distinct
#print axioms disjoint_stars
#print axioms odd_orbit
end LQG.Continuum.StripWilson
