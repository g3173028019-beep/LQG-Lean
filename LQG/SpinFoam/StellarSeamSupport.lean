import Lean
namespace LQG.SpinFoam.StellarSeamSupport
theorem residual (F E t k D chi : Int) (hu : F-E+t=chi) (he : 2*E=3*t+k)
 (hk : 2*k≤D) (hk0 : 0≤k) (hchi : chi≤1) : 6*F-3*t-2*D≤6 := by omega
theorem noPure (F D : Int) (h : 3*F≤D) : 6*F-2*D≤0 := by omega
theorem sparseCenters (V F lo hi J : Int) (h : 2*F=V+4) (split : lo+hi=F)
 (inc : 12*hi≤3*V) (greedy : lo≤12*J) : V≤48*J := by omega
theorem defCount (m n : Nat) (h : 2*n≤4*m) : n≤2*m := by omega
theorem triFusionVacuum (a h : Nat) (h1 : a≤h+0) (h2 : h≤a+0) : a=h := by omega
#print axioms residual
#print axioms sparseCenters
end LQG.SpinFoam.StellarSeamSupport
