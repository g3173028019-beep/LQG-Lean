namespace LQG.Geometry.QSDLevelOneFiber
theorem dimensions :
 (6*(3+6):Nat)=54 ∧ 54-3=51 ∧ 6*3=18 ∧ 6*6-3=33 ∧ 33-3*6=15 := by decide
theorem five_roots (t : Int) :
 (t-810)^2-54^2*29=t^2-1620*t+571536 := by grind
theorem distinct_ranges : 54^2*29 > (289:Int)^2 ∧ 54^2*29 < (291:Int)^2 := by decide
#print axioms dimensions
#print axioms five_roots
end LQG.Geometry.QSDLevelOneFiber
