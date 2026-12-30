import Lean

/-! Scale and exact tracefree/Weyl launch arithmetic for the original
positive Gaussian nonzero-current joint Regge history. The measured
stress transport and four-dimensional tensor/geometry estimates
are in the companion analytical note. -/
namespace LQG.Geometry.HLLActualGaussianCurrentWeylRegge

/-- C^3 metric reconstruction: r=h^2, sampling/bins h^8. -/
theorem threeDerivativeScale :
    (8:Nat)-3*2=2 ∧ 8-2*2=4 ∧ 8-1*2=6 := by decide +kernel

/-- At the chosen material point Hess H=diag(-u,0,0).
The three diagonal values of -tracefree Hess H in units u/3
are (2,-1,-1). -/
theorem launchWeylTracefree :
    (2:Int)+(-1)+(-1)=0 ∧ 0<(2:Int) := by decide +kernel

/-- Trace of the linear three-dimensional Ricci variation of
a launch 2 H delta is -4 Delta H; its tracefree x entry after
multiplying by 3 is -3 H_xx + Delta H. -/
theorem launchRicciTrace (x y z : Int) :
    (-x-(x+y+z))+(-y-(x+y+z))+(-z-(x+y+z)) = -4*(x+y+z) := by omega

theorem launchXTracefree (u v : Int) (hx : v = -u) :
    -3*v+v=2*u := by omega

/-- The initial energy constraint of flat q, K=-H I gives
K^2-K_ij K^ij=(9-3) H^2=6 H^2. -/
theorem launchEnergyFactor :
    (3:Nat)^2-3=6 ∧ 6/2=3 := by decide +kernel

end LQG.Geometry.HLLActualGaussianCurrentWeylRegge
