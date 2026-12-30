import LQG.Canonical.SecondActualBirth
import LQG.Canonical.NestedSpecialLoops
/-! The nonzero second-birth norm survives closing BOTH independent
loop holonomies. The result is a bilinear identity for actual SU(2)
functions on the nested analytic two-petal graphs, not merely for
uncontracted creation labels in the abstract four-energy compression. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset MeasureTheory LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
open LQG.Kinematics.Graph (SU2 H)
def schurClose (v:Index 6→ℂ) (q p:Pair) (g:SU2):ℂ:=(Real.sqrt 2:ℂ)*closed g (chart v q) p
theorem close_unitary (x y:Index 6→ℂ):
    (∑q:Pair,∑p:Pair,∫g,star (schurClose x q p g)*schurClose y q p g ∂H)=star x ⬝ᵥy:=by
  have sq:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast (Real.sq_sqrt (by norm_num:0≤(2:ℝ)))
  have c(a b:ℂ):star (((Real.sqrt 2:ℝ):ℂ)*a)*(((Real.sqrt 2:ℝ):ℂ)*b)=2*(star a*b):=by
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    linear_combination (norm:=ring) ((starRingEnd ℂ) a*b)*sq
  have cancel(z:ℂ):(2:ℂ)*(z/2)=z:=by ring
  simp only [schurClose,c,integral_const_mul,haar_open,cancel]
  unfold dotProduct;rw [←sixCoords.sum_comp]
  simp only [Fintype.sum_prod_type,Pi.star_apply];rfl
def front (old κ:ℝ) (x:B→ℂ) (d:Fin 6) (h g:SU2) (q p:Pair):ℂ:=
  schurClose (second κ (row old x d) h) q p g
def twoHaar (old κ:ℝ) (x y:B→ℂ):ℂ:=∑d:Fin 6,∫h,∑q:Pair,∑p:Pair,
  ∫g,star (front old κ x d h g q p)*front old κ y d h g q p ∂H ∂H
theorem continuous_second (κ:ℝ) (v:Index 6→ℂ) (p:Index 6):Continuous (fun g=>second κ v g p):=by
  simp_rw [amplitude]
  exact continuous_const.mul (SpecialLoop.synth_cont _ _ SpecialLoop.loop_cont)
theorem from_both_haar (old κ:ℝ) (x y:B→ℂ) (hy:gauss leg y):
    twoHaar old κ x y=((12*old^2*κ^2:ℝ):ℂ)*(star x ⬝ᵥy):=by
  rw [←escaped_norm _ _ _ _ hy];unfold twoHaar front jointSecond
  simp only [close_unitary];apply sum_congr rfl;intro d _
  change (∫g,∑p:Index 6,star (second κ (row old x d) g p)*second κ (row old y d) g p ∂H)=_
  rw [integral_finsetSum (f:=fun p g=>star (second κ (row old x d) g p)*second κ (row old y d) g p) univ
    (fun p _=>SpecialLoop.intc ((continuous_second _ _ _).star.mul (continuous_second _ _ _)))]
  rfl
#print axioms close_unitary
#print axioms from_both_haar
end
end LQG.Canonical.ChildOpen
