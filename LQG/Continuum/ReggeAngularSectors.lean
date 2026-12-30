import Std
/-! Azimuth is not assumed smeared into a homogeneous ring. Count
the actual vertices (or whole trapezoid columns, labelled by their
right rim ray) in a fixed rational longitude sector (a/q,b/q].
The last index m labels the same periodic seam as zero. The finite
discrepancy from the uniform angular fraction is <1 vertex,
simultaneously for every latitude and physical strip width. -/
namespace LQG.Continuum.LatitudeRegge
def sectorRays (m a b q:Nat):List Nat:=
 List.range' (m*a/q+1) (m*b/q-m*a/q)
theorem actual_rays (m a b q k:Nat)(ab:a ≤ b)(bq:b ≤ q)(pos:0<q):
 k∈sectorRays m a b q ↔ 0<k ∧ k ≤ m ∧ m*a<k*q ∧ k*q ≤ m*b:=by
 have lo:m*a/q ≤ m*b/q:=Nat.div_le_div_right (Nat.mul_le_mul_left m ab)
 have u:m*b/q ≤ m:=by
   apply (Nat.div_le_iff_le_mul pos).mpr
   have w:=Nat.mul_le_mul_left m bq;omega
 rw [sectorRays,List.mem_range'_1,←Nat.div_lt_iff_lt_mul pos,←Nat.le_div_iff_mul_le pos]
 generalize A:m*a/q=x at *
 generalize B:m*b/q=y at *
 omega

/-- Error certificate in integers, no real floor/reindexing input. -/
theorem one_ray_error (m a b q:Nat)(ab:a ≤ b)(pos:0<q):
 q*(sectorRays m a b q).length < m*(b-a)+q ∧
 m*(b-a)<q*(sectorRays m a b q).length+q:=by
 have lo:m*a/q ≤ m*b/q:=Nat.div_le_div_right (Nat.mul_le_mul_left m ab)
 have x:=Nat.mod_add_div (m*a) q;have y:=Nat.mod_add_div (m*b) q
 have p:=Nat.mod_lt (m*a) pos;have t:=Nat.mod_lt (m*b) pos
 have w:q*(m*b/q-m*a/q)+q*(m*a/q)=q*(m*b/q):=by
   rw [←Nat.mul_add,Nat.sub_add_cancel lo]
 have z:m*(b-a)+m*a=m*b:=by rw [←Nat.mul_add,Nat.sub_add_cancel ab]
 simp only [sectorRays,List.length_range'];omega
#print axioms actual_rays
#print axioms one_ray_error
end LQG.Continuum.LatitudeRegge
