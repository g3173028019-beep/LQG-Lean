import LQG.Canonical.IteratedHolonomyFlux
import LQG.Canonical.ChildBandProbabilities
/-! An actual second Euclidean creation, not an eigenvalue of the
zero/one-loop compression. Choose the transverse pair consisting of
BOTH flags of the first special loop. The traceless holonomy readout
forces those two half-spins into a triplet. The new flux norm and Haar
law then give a nonzero exact matrix-element norm in that channel. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def row (κ:ℝ) (w:B→ℂ) (d:Fin 6):Index 6→ℂ:=fun q=>bornVec κ w (d,q)
theorem open_triplet (w:B→ℂ) (p:Index 6):lift w (p ∘Equiv.swap (4:Fin 6) 5)=lift w p:=by
  change R (slice w (pass p)) ((p 0,p 1),(p 5,p 4))=R (slice w (pass p)) ((p 0,p 1),(p 4,p 5))
  exact R_symmetric _ _ _ _
theorem triplet (κ:ℝ) (w:B→ℂ) (d:Fin 6):dip 4 5*ᵥrow κ w d=((1/4:ℝ):ℂ) •row κ w d:=by
  funext p;rw [HalfArray.exchange 4 5 (by decide)]
  simp only [row,bornVec,HalfArray.swap,open_triplet,Pi.smul_apply,smul_eq_mul];push_cast;ring
theorem transverse_new:0<SixChild.gram 4 5:=(SixChild.mask 4 5).mpr (by decide)
def second (κ:ℝ) (v:Index 6→ℂ) (g:SU2) (p:Index 6):ℂ:=
  (κ:ℂ)*(Iterate.grow 4 5 v g p+Iterate.grow 5 4 v g⁻¹ p)
theorem amplitude (κ:ℝ) (v:Index 6→ℂ) (g:SU2) (p:Index 6):
    second κ v g p=2*(κ:ℂ)*Iterate.grow 4 5 v g p:=by
  rw [second,Iterate.reverse 4 5 (by decide)];ring
theorem new_mean (κ:ℝ) (v:Index 6→ℂ) (p:Index 6):(∫g,second κ v g p ∂H)=0:=by
  simp_rw [amplitude];rw [integral_const_mul,Iterate.center,mul_zero]
theorem each_second (old κ:ℝ) (v w:B→ℂ) (d:Fin 6):
    Iterate.gram (second κ (row old v d)) (second κ (row old w d))=
      ((κ^2:ℝ):ℂ)*(star (row old v d) ⬝ᵥrow old w d):=by
  let x:=row old v d;let y:=row old w d
  have e(p:Index 6)(g:SU2):
    star (second κ x g p)*second κ y g p=(4*(κ:ℂ)^2)*(star (Iterate.grow 4 5 x g p)*Iterate.grow 4 5 y g p):=by
    rw [amplitude,amplitude];simp [Complex.star_def];ring
  have schur:=Iterate.spin_norm (4:Fin 6) 5 (by decide) x y (1/4) (triplet old w d)
  calc
    _=(4*(κ:ℂ)^2)*Iterate.gram (Iterate.grow 4 5 x) (Iterate.grow 4 5 y):=by
      change Iterate.gram (second κ x) (second κ y)=(4*(κ:ℂ)^2)*Iterate.gram (Iterate.grow 4 5 x) (Iterate.grow 4 5 y)
      unfold Iterate.gram;simp only [e,integral_const_mul,Finset.mul_sum]
    _=_:=by rw [schur];dsimp only [x,y];push_cast;ring
def jointSecond (old κ:ℝ) (v w:B→ℂ):ℂ:=
  ∑d:Fin 6,Iterate.gram (second κ (row old v d)) (second κ (row old w d))
theorem escaped_norm (old κ:ℝ) (x y:B→ℂ) (hy:gauss leg y):
    jointSecond old κ x y=((12*old^2*κ^2:ℝ):ℂ)*(star x ⬝ᵥy):=by
  unfold jointSecond;simp_rw [each_second];rw [←Finset.mul_sum]
  have r:(∑d:Fin 6,star (row old x d) ⬝ᵥrow old y d)=star (bornVec old x) ⬝ᵥbornVec old y:=by
    unfold dotProduct;rw [Fintype.sum_prod_type];rfl
  rw [r,born_norm _ _ _ hy];push_cast;ring
#print axioms open_triplet
#print axioms each_second
#print axioms escaped_norm
end
end LQG.Canonical.ChildOpen
