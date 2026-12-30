import LQG.SpinFoam.ReggeSpinLiftSigns
import LQG.SpinFoam.PhysicalReggeWindow

/-! On the true scaled-label off-shell integrand (not just its value at a
critical point), center signs multiply as the tensor product of four
node-center characters. Admissibility makes every one trivial. Summing
sixteen lifted local integrals is exact for every m; the parity-reversed
geometric orbit, if present, has its own sixteen, not a 32-fold weight
inside either one-lift Hessian. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Finset SpinLift MeasureTheory
open scoped BigOperators
noncomputable section
variable (S:CriticalConfiguration)
def freeSigns(b:Fin 4→Bool):Tet→Bool:=Fin.cases false b
def liftedScaled(p:Face→ℝ)(m:ℕ)(b:Fin 4→Bool)(q:LieDomain):ℂ:=∏e:Face,
   coherentKernel (S.D.twoSpin e*m) (m*p e)
    (transport (S.movingFrame e.1.1 q*centralFrame (freeSigns b e.1.1)) (S.ray e q))
    (transport (S.movingFrame e.1.2 q*centralFrame (freeSigns b e.1.2)) (S.ray e q)) (S.D.front e) (S.D.back e)
theorem whole_character(p:Face→ℝ)(m:ℕ)(b:Fin 4→Bool)(q:LieDomain):
    S.liftedScaled p m b q=(liftCharacter S.D.twoSpin (freeSigns b))^m*S.scaledKernel p m q:=by
  have fac(e:Face):fieldK (S.D.twoSpin e*m) (m*p e) (S.D.front e) (S.D.back e) (S.ends e q)=
    coherentKernel (S.D.twoSpin e*m) (m*p e) (transport (S.movingFrame e.1.1 q) (S.ray e q))
       (transport (S.movingFrame e.1.2 q) (S.ray e q)) (S.D.front e) (S.D.back e):=by rw [S.true_spins];rfl
  unfold liftedScaled liftCharacter scaledKernel
  simp only [transport_mul_frame,both_signs,prod_mul_distrib,←fac,pow_mul,prod_pow]
theorem all_lifts_equal(p:Face→ℝ)(m:ℕ)(ad:∀i,Even (degree S.D.twoSpin i))(b:Fin 4→Bool):
    S.liftedScaled p m b = S.scaledKernel p m:=by
  funext q;rw [S.whole_character,invariant _ ad,one_pow,one_mul]
theorem sixteen_local(p:Face→ℝ)(m:ℕ)(ad:∀i,Even (degree S.D.twoSpin i))(ρ:LieDomain→ℂ):
    (∑b:Fin 4→Bool, ∫q:LieDomain,S.liftedScaled p m b q*ρ q)=16*∫q:LieDomain,S.scaledKernel p m q*ρ q:=by
  simp_rw [S.all_lifts_equal p m ad]
  simp [Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ]
#print axioms all_lifts_equal
#print axioms sixteen_local
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
