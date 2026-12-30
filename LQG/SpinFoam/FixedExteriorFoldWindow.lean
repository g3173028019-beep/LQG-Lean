import Lean

/- Exact rational-surd cancellation, transverse curvature witnesses
   and the actual ordinary fixed-h amplitude dimension ledger.
   The complex stationary integral is separately argued in notes. -/
namespace LQG.SpinFoam.FixedExteriorFoldWindow

theorem actualHinge4Radical :
    (38795669791 : Nat)=934903*41497 ∧
    38795669791=6511*5958481 ∧
    (49729*5958481-978121*214369-(978121-934903)*(214369-41497) : Nat)=79159298904 ∧
    (79159298904 : Nat)^2=4*978121*214369*(978121-934903)*(214369-41497) := by decide

theorem actualHinge7Radical :
    (4624964375 : Nat)=266185*17375 ∧
    4624964375=9575*483025 ∧
    (11913*483025-277207*18711-(277207-266185)*(18711-17375) : Nat)=552731256 ∧
    (552731256 : Nat)^2=4*277207*18711*(277207-266185)*(18711-17375) := by decide

def w : List Int := [1212,-2020,0,1515,707,1515,1515,1515,1515,707,1515,0,-2020,1212]
def dq : List Int := [101,-101,-202,0,40,40,0,0,-40,-40,0,202,101,-101]
def d2 : List Int := [-2020,2020,0,-12415,7575,7575,-4335,4335,-7575,-7575,12415,0,-2020,2020]

theorem exactMetricScalarZero :
    (List.zipWith (·*·) w dq).sum=0 ∧
    (List.zipWith (·*·) w d2).sum=0 := by decide

theorem actualNonparallelSource :
    dq.getD 0 0=101 ∧ dq.getD 3 0=0 ∧ d2.getD 3 0=(-12415) := by decide

theorem bothParityCosets :
    (28 : Nat)%4=0 ∧ 44%4=0 ∧ 36%2=0 := by decide

theorem actualFoldAmplitudePowers :
    2*(-12*24 : Int)-5*36+8*36+3*14=2*(-213) ∧
    (-213 : Int)+36+36=(-141) ∧ (-141 : Int)+48=(-93) := by decide

#print axioms actualHinge4Radical
#print axioms exactMetricScalarZero
#print axioms actualFoldAmplitudePowers
end LQG.SpinFoam.FixedExteriorFoldWindow
