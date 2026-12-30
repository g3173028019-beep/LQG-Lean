import LQG.Canonical.LorentzianVertex
/-! Three recoupling channels in the actual complete Gauss doublet.
Complementary half-spin transpositions agree there. Their pairwise
incompatibility is retained when incidence counts vary by wedge. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite
open LQG.Geometry.TetraGrasp LQG.Geometry.PauliGrasp
open LQG.Canonical.CoarseTetra (pack)
def meanW (c:ℝ):ℝ:=(antisym c+symmVal c)/2
def contrast (c:ℝ):ℝ:=(symmVal c-antisym c)/2
theorem affine_action (c:ℝ) (i j:Fin 4) (hi:i≠j) (v:B→ℂ):
    wedge c i j*ᵥv=(meanW c:ℂ) •v+(contrast c:ℂ) •exchange i j v:=by
  rw [resolve c i j hi];funext p;simp [sector,meanW,contrast];ring
/-- Two zero-sum contrast coordinates. Order of classes: (01|23),
(02|13), (03|12). Diagonal entries are never used. -/
def rowA (i j:Fin 4):ℝ:=(![![0,1,0,-1],![1,0,-1,0],![0,-1,0,1],![-1,0,1,0]]:Fin 4→Fin 4→ℝ) i j
def rowB (i j:Fin 4):ℝ:=(![![0,0,1,-1],![0,0,-1,1],![1,-1,0,0],![-1,1,0,0]]:Fin 4→Fin 4→ℝ) i j
theorem two_coordinates (u v u' v':ℂ):
    pack u v=pack u' v' ↔ u=u' ∧ v=v':=by
  constructor
  · intro h
    constructor
    · simpa [pack,toState,sample,pair,eps,basis,bOf] using congrFun h (![(0:Fin 2),1,0,1]:B)
    · simpa [pack,toState,sample,pair,eps,basis,bOf] using congrFun h (![(0:Fin 2),0,1,1]:B)
  · rintro ⟨rfl,rfl⟩;rfl
theorem resolution_symmetry (i j:Fin 4) (hi:i≠j) (u v:ℂ):
    exchange i j (pack u v)=
      pack (((rowB i j:ℂ)-rowA i j)*u-(rowA i j:ℂ)*v)
        (-(rowB i j:ℂ)*u+((rowA i j:ℂ)-rowB i j)*v):=by
  fin_cases i <;> fin_cases j <;> first | exact (hi rfl).elim | skip
  all_goals
    funext s
    simp [exchange,pack,toState,sample,pair,eps,Function.comp_apply,Equiv.swap_apply_def,rowA,rowB]
    <;>ring
theorem linear_pack (a b u v x y:ℂ):a •pack u v+b •pack x y=pack (a*u+b*x) (a*v+b*y):=by
  funext s;simp [pack,toState,sample,pair];ring
#print axioms affine_action
#print axioms resolution_symmetry
#print axioms two_coordinates
end
end LQG.Canonical.WedgeDynamics
