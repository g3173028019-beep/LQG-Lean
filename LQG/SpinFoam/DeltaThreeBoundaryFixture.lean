import LQG.SpinFoam.ClampedReggeGram
namespace LQG.SpinFoam.DeltaThreeBoundaryFixture
open Lean.Grind Std LQG.SpinFoam.ClampedReggeGram
variable {K : Type} [Field K]
/-- A,B,z are three times the two squared transverse lengths and their dot product. -/
def area36 (a b z : K) : K := 12*(a+b-2*z)+a*b-z^2
def outer9 (a b z : K) : K := 3*(a+b-2*z)+a*b-z^2

theorem square_offset (u : K) (c : K) (H : u^2=c) :
    (u-12)^2=c+144-24*u := by
  calc _=u^2+144-24*u := by grind only
       _=_ := by rw [H]

theorem boundary_areas (u v : K) (U : u^2=209) (V : v^2=69) :
    area36 1 6 (u-12)=25 ∧ area36 6 13 (-9:K)=441 ∧ area36 13 1 (v-12)=256 := by
  have A:=square_offset u 209 U; have B:=square_offset v 69 V
  unfold area36; constructor
  · rw [A];grind only
  · constructor
    · grind only
    · rw [B];grind only

theorem tetra_metrics (u v : K) (U : u^2=209) (V : v^2=69) :
    outer9 1 6 (u-12)=18*u-254 ∧ outer9 6 13 (-9:K)=108 ∧ outer9 13 1 (v-12)=18*v-86 := by
  have A:=square_offset u 209 U; have B:=square_offset v 69 V
  unfold outer9; constructor
  · rw [A];grind only
  · constructor
    · grind only
    · rw [B];grind only

def obstruction (u v : K) : K := 4231-264*u-180*v+9*u*v

theorem gram_witness (u v : K) (U : u^2=209) (V : v^2=69) :
    tri 1 (u-12) (v-12) 6 (-9) 13 = -2*obstruction u v := by
  have A:=square_offset u 209 U; have B:=square_offset v 69 V
  unfold tri obstruction; rw [A,B];grind only

theorem elimination (u v : K) (U : u^2=209) (V : v^2=69) (H : obstruction u v=0) :
    (424343600:K)=0 := by
  unfold obstruction at H
  have e : 4231-264*u=(180-9*u)*v := by grind only
  have ee : (4231-264*u)^2=69*(180-9*u)^2 := by
    calc _=((180-9*u)*v)^2 := by rw [e]
         _=v^2*(180-9*u)^2 := by grind only
         _=_ := by rw [V]
  have p : 29064124-2010408*u=0 := by
    calc _=(4231-264*u)^2-69*(180-9*u)^2-64107*(u^2-209) := by grind only
         _=0 := by rw [ee,U];grind only
  have ep : (29064124:K)=2010408*u := by grind only
  have pp : (29064124:K)^2=2010408^2*209 := by
    calc _=(2010408*u)^2 := by rw [ep]
         _=2010408^2*u^2 := by grind only
         _=_ := by rw [U]
  calc (424343600:K)=2010408^2*209-29064124^2 := by grind only
       _=0 := by rw [←pp];grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem not_flat (u v : K) (U : u^2=209) (V : v^2=69) :
    tri 1 (u-12) (v-12) 6 (-9) 13 ≠ 0 := by
  rw [gram_witness u v U V];intro bad
  have z : obstruction u v=0 := by grind
  have absurd:=elimination u v U V z
  grind
#print axioms boundary_areas
#print axioms not_flat
end LQG.SpinFoam.DeltaThreeBoundaryFixture
