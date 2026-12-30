import LQG.SpinFoam.MelonVacuumInfiniteChart

/-! Exact incidence transform for the monomial weights of the six
internal spin labels. All seven cut coordinates couple several faces.
A singleton cut has three edges and a 2+2 cut four. This is the
multi-fugacity refinement of the total-spin grade: no independent
single-face fugacity remains after resolving the complete Gauss
support. Here the nonnegative integer exponent algebra is checked
directly, before introducing complex return multipliers. -/
namespace LQG.SpinFoam.BulkParity

def weightedGrade (r n : Labels) : Nat :=
  r.l01*n.l01+r.l02*n.l02+r.l03*n.l03+r.l12*n.l12+r.l13*n.l13+r.l23*n.l23

/-- The test weights in complementary-edge order; applied to cut
coordinates, these are precisely the sums across the cut. -/
def cutCosts (r : Labels) : CutCoordinates :=
  let m := opposite r
  ⟨m.l01+m.l02+m.l03,m.l01+m.l12+m.l13,
   m.l02+m.l12+m.l23,m.l03+m.l13+m.l23,
   m.l02+m.l03+m.l12+m.l13,m.l01+m.l03+m.l12+m.l23,
   m.l01+m.l02+m.l13+m.l23⟩

def dotCuts (w c : CutCoordinates) : Nat :=
  w.a0*c.a0+w.a1*c.a1+w.a2*c.a2+w.a3*c.a3+
    w.b01*c.b01+w.b02*c.b02+w.b03*c.b03

theorem cut_weighted_grade (r : Labels) (c : CutCoordinates) :
    weightedGrade r (melonLabel c)=dotCuts (cutCosts r) c := by
  cases r
  cases c
  unfold weightedGrade melonLabel opposite cutEncode cutCosts dotCuts
  dsimp only
  simp only [opposite,Nat.mul_add,Nat.add_mul]
  omega

theorem unit_costs :
    cutCosts ⟨1,1,1,1,1,1⟩=⟨3,3,3,3,4,4,4⟩ := rfl

def basisCost (i : Fin 6) : Labels :=
  ⟨if i.val=0 then 1 else 0,
   if i.val=1 then 1 else 0,
   if i.val=2 then 1 else 0,
   if i.val=3 then 1 else 0,
   if i.val=4 then 1 else 0,
   if i.val=5 then 1 else 0⟩

def coordinate (n : Labels) (i : Fin 6) : Nat :=
  if i.val=0 then n.l01 else if i.val=1 then n.l02
  else if i.val=2 then n.l03 else if i.val=3 then n.l12
  else if i.val=4 then n.l13 else n.l23

theorem weighted_basis (n : Labels) (i : Fin 6) :
    weightedGrade (basisCost i) n=coordinate n i := by
  have H : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 := by omega
  rcases H with h|h|h|h|h|h <;> simp [weightedGrade,basisCost,coordinate,h]

theorem coordinate_cut_map (c : CutCoordinates) (i : Fin 6) :
    coordinate (melonLabel c) i=dotCuts (cutCosts (basisCost i)) c := by
  rw [←weighted_basis,cut_weighted_grade]

/-- The actual spin powers are nonnegative linear forms in chart
variables. A nonzero singleton (or pair) chart variable affects at
least three (or four) independent face labels. -/
theorem each_weight_linear (t : CutChart) (i : Fin 6) :
    coordinate (labelFromChart t) i =
      dotCuts (cutCosts (basisCost i)) (composeCuts t.1 (pairsFromChart t.2)) :=
  coordinate_cut_map _ _

#print axioms cut_weighted_grade
#print axioms coordinate_cut_map
#print axioms each_weight_linear
end LQG.SpinFoam.BulkParity
