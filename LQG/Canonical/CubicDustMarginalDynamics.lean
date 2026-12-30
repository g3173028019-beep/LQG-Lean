import Std
namespace LQG.Canonical.CubicDustMarginalDynamics
def freq (twist high : Bool) : Int := (if high then 11 else 7) * (3 + (if twist then 2 else -2))
theorem pure_bands (i j : Bool) : freq i i ≠ freq j (!j) := by cases i <;> cases j <;> decide
theorem revival : (freq true true - freq false false) % 48 = 0 ∧ (freq true false - freq false true) % 48 = 24 := by decide
def bianchi (shift scale : Bool) : Int := let k : Int := if shift then 2 else 1; if scale then 4*k+4+k else 2*(k+1+k)
theorem smooth_bands (i j : Bool) : bianchi i i ≠ bianchi j (!j) := by cases i <;> cases j <;> decide
end LQG.Canonical.CubicDustMarginalDynamics
