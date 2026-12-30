/- Upper error bounds for the actual 4×4 square-root-volume Lorentz transfer
in the fixed dyadic probe chart. Entries below are micro-units,
scaled column weights (1,1,6,18). The companion residual proof supplies
the entrywise enclosures. A strictly dominant square matrix is nonsingular
(apply one row to a hypothetical null vector at a maximal component). -/
namespace LQG.Geometry.QSDMasterTransferDominance
theorem row0 : (61515591 : Int) - (192506 + 6*210393 + 18*86444) > 58000000 := by decide
theorem row1 : (44663613 : Int) - (195295 + 6*215235 + 18*88441) > 41000000 := by decide
theorem row2 : (6*1650689 : Int) - (184616 + 186352 + 18*83639) > 8000000 := by decide
theorem row3 : (18*98445 : Int) - (183610 + 185552 + 6*202565) > 180000 := by decide
-- For 0 < x ≤ 1 the negative terms of p(x)/x cannot cancel its constant.
-- (The 13-dimensional spectral reduction gives exactly the p used here.)
theorem small_gap : (3615009161497493760 : Int) >
  17292 + 292521973644 + 123636415505865696 := by decide
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms small_gap
end LQG.Geometry.QSDMasterTransferDominance
