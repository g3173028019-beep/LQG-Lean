import LQG.Geometry.ALM2015CollectiveSpinChannelData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem rootActualCouplings :
    (spinRows 8 [0,1] 8 4 root && spinRows 8 [2,3] 8 4 root &&
     spinRows 8 [0,1,2,3] 0 4 root && spinRows 8 [4,5] 0 4 root &&
     spinRows 8 [6,7] 0 4 root && spinRows 8 (List.range 8) 0 4 root)=true := by decide
#print axioms rootActualCouplings
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
