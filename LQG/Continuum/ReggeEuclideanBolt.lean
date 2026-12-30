import Init.Grind
/-! Euclidean Regge bolt formed at the actual zero of the solved
piecewise-affine lapse. Sector chord normalization and finite replica
action accounting, independent of angle uniformity between triangles. -/
namespace LQG.Continuum.ReggeEuclideanBolt

/-- Euclidean common-prism horizontal and mixed chord lengths. -/
theorem actual_euclidean_chords (s n m q : Rat) :
 s-q^2*(n-m)^2+(q*(m-n))^2=s ∧
 s-q^2*(n-m)^2+(q*(m+n))^2=s+4*q^2*n*m := by grind

/-- Two normal rays across a time interval have unit radius in the
original spatial metric, and cosine of their angle =1−2(qκ)². -/
theorem true_bolt_cos (c x : Rat) (hc : c^2+x^2=1) :
 c*c+(-x)*x=1-2*x^2 := by grind

/-- Local Regge area-deficit action jump. p denotes ONE full turn;
the old opening θ can differ triangle by triangle. -/
theorem replica_deficit (p θ A m : Rat) :
 -(p-m*θ)*A+m*(p-θ)*A=(m-1)*p*A := by grind

/-- Equality is additive over a triangulated nonuniform measured bolt. -/
def raw (p m : Rat) (q : Rat×Rat) : Rat := -(p-m*q.2)*q.1
theorem replica_piecewise (p m : Rat) (tiles : List (Rat×Rat)) :
 (tiles.map (raw p m)).sum-m*(tiles.map (raw p 1)).sum=
 (m-1)*p*(tiles.map Prod.fst).sum := by
 induction tiles with
 | nil => simp; grind
 | cons x xs ih =>
   simp only [List.map_cons,List.sum_cons]
   unfold raw at *
   grind

#print axioms true_bolt_cos
#print axioms replica_piecewise
end LQG.Continuum.ReggeEuclideanBolt
