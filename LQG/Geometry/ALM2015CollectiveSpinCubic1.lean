import LQG.Geometry.ALM2015CollectiveSpinMagneticData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
/-- The original cubic commutes with total magnetic generator;
    Section 3 checks the input M=+1/2.  Verify each compatible
    output row by the literal grouped Pauli action and every
    other stored row is zero. -/
theorem directA1 :
    (List.range 128).all (fun r =>
      if (List.range 7).countP (bit 7 r)==3 then
        atV a1 r ==
          groupedTriple p1 r [0,1] [2,3] [4,6] -
          groupedTriple p1 r [0,1] [2,3] [5] +
          groupedTriple p1 r [0,1] [4,6] [5] -
          groupedTriple p1 r [2,3] [4,6] [5]
      else atV a1 r==0) = true := by decide
#print axioms directA1
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
