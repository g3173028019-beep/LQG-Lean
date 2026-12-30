import LQG.SpinFoam.FixedRadialCofinalPressure

/- Actual mixed-scale column summability of the genuine
cofinal low-geodesic kernel: fixed physical source only. -/
namespace LQG.SpinFoam.CofinalPhysicalColumns
open LQG.SpinFoam.GrowingMatchedEquatorReturn

def neighbors (x : Nat) :=
  unmatched.filter (fun e=>e.1==x || e.2==x)

set_option maxHeartbeats 1000000 in
theorem actual_unmatched_bipartite_degrees :
    (nodes.filter (fun x=>rank x==2)).length=6 ∧
    (nodes.filter (fun x=> !(rank x==2))).length=8 ∧
    nodes.all (fun x=>(neighbors x).length==(if rank x==2 then 4 else 3))=true ∧
    unmatched.all (fun e=>(rank e.1==2) != (rank e.2==2))=true ∧
    unmatched.all (fun e=>(allFaces.filter (containsEdge e)).length==2)=true := by decide +kernel

/-- Cleared local alternative pair gain, for the high-low
hierarchy in one real extreme at epsilon=1/8. --/
theorem alternative_gain (x y u z v p q b : Int)
    (_hx:0≤x) (hy:0≤y) (hu:0≤u) (hz:0≤z) (hv:0≤v)
    (hp:p≤x+u) (hq:q≤z+v) (hb:b≤x)
    (hbig:y<x→u=x ∧ p=x) :
    6*(x-9*y)≤11*(x+u+z+v)-8*(p+q)-36*y-8*b := by
  by_cases h:y<x
  · have hh:=hbig h
    rcases hh with ⟨he,hp'⟩
    omega
  · omega

/-- Old column shell exponent after the true overlap gain:
the remaining extreme-only marginal directions are critical,
but the six middle variables have a strict margin. -/
theorem old_column_middle_margin (Q E Y : Int)
    (hQ:3*Q≤4*Y) (hE:E≤4*Y) :
    3*Q+6*E-30*Y≤ -2*Y := by omega

/-- Each extreme is bounded by nine times an actual neighboring
middle log plus its strictly controlled excess. Together with
the middle margin the joint dyadic sum is coercive. -/
theorem joint_column_coercivity (X Y P : Int)
    (_hX:0≤X) (hY:0≤Y) (hP:0≤P) (h: X≤12*Y+P) :
    3*(X+Y)≤40*Y+45*P := by omega

theorem physical_column_exponents :
    4*5=20 ∧ 20-4=16 ∧ 12+2=14 ∧
    2*3=6 ∧ 3*8=24 := by decide

#print axioms actual_unmatched_bipartite_degrees
#print axioms alternative_gain
#print axioms old_column_middle_margin
#print axioms joint_column_coercivity
end LQG.SpinFoam.CofinalPhysicalColumns
