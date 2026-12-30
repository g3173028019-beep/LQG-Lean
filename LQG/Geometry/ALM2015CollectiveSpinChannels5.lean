import LQG.Geometry.ALM2015CollectiveSpinChannelData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem channels5 : ([5].all checkChannel)=true := by decide
#print axioms channels5
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
