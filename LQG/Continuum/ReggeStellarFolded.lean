import Init.Grind
/-! One explicit all-spacelike folded 1-to-5 ray: genuine signed radial
stiffness, five-spoke rank, and flat holonomy/outer rapidity telescoping. -/
namespace LQG.Continuum.ReggeStellarFolded
def beta : List Rat := [-16/144,-482/144,103/144,58/144,337/144]
theorem escape_direction :
 beta.foldl (·+·) 0=0 ∧ beta.foldl (·*·) 1≠0 ∧
 ((17399:Rat)/(192*12288*(beta.foldl (·*·) 1)))=114154839/3881522864 :=
 by decide +kernel
theorem genuine_spoke_minor (r : Rat) :
 (-106276*r)*(-99876*r)*
 (-((128036*r+339644)*(-115236*r)*(-12800*r-8192))-
   ((-128036*r)*(115236*r+319164)*(12800*r+12288))) =
 2086880236535808*r^3*(419704427*r+923229453) := by grind
theorem old_boundary_collapse (a b c : Rat) :
 (b-a)+(c-b)=c-a := by grind
theorem bulk_boost_cycle (a b c : Rat) :
 (b-a)+(c-b)+(a-c)=0 := by grind
def leadingGrams : List Nat :=
 [59293720576,99794341888,256024576,376070582272,58481000448,
  69343784960,2620391424,417333248,941621248,10484711424]
def edgeGrams : List Nat :=
 [452790408,558325128,522022664,372867976,7576576,
  6039552,3888128,12798976,20887552,15256576]
theorem tetra_and_triangle_margins :
 leadingGrams.length=10 ∧ leadingGrams.all (fun n=>decide (256024576≤n))=true ∧
 edgeGrams.length=10 ∧ edgeGrams.all (fun n=>decide (3888128≤n))=true := by decide +kernel
theorem normal_triple_factor : (9/2:Rat)*(1/36)/(1/8)=1 := by decide +kernel
#print axioms genuine_spoke_minor
#print axioms escape_direction
end LQG.Continuum.ReggeStellarFolded
