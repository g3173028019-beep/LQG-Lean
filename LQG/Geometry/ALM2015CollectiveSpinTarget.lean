import LQG.Geometry.ALM2015CollectiveSpinChannelData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem targetActualCouplings :
    (spinRows 8 [0,1] 8 4 target && spinRows 8 [2,3] 8 4 target &&
     spinRows 8 [0,1,7] 15 4 target && spinRows 8 [2,3,6] 3 4 target &&
     spinRows 8 [4,5] 8 4 target && spinRows 8 (List.range 8) 0 4 target)=true := by decide
#print axioms targetActualCouplings
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
