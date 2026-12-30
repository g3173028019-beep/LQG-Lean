import LQG.Canonical.OppositeRefinement
import LQG.Canonical.FourEdgeDipole
import LQG.Canonical.SymmetricVertexWitness
/-! Coherent projection of two Euclidean births onto the three final
unmarked graphs whose two petals use complementary old germs. All ten
original and extra edge holonomies are Haar integrated. -/
namespace LQG.Canonical.SpecialLoop.Opposite
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (leg)
def joined (a b:ℝ)(w:B→ℂ)(g:PairSpace)(p:B):ℂ:=∑m,localWave a b m w p (g m)
def commonGram (a b:ℝ)(v w:B→ℂ):ℂ:=∑p:B,∫g:PairSpace,star (joined a b v g p)*joined a b w g p ∂commonH
theorem same_pair (a b:ℝ)(m:Fin 3)(v w:B→ℂ):
    (∑p:B,∫g:PairSpace,star (localWave a b m v p (g m))*localWave a b m w p (g m) ∂commonH)=
    bilinear (both a b m v) (both a b m w):=by
  let f (p:B) (z:PairG):ℂ:=star (localWave a b m v p z)*localWave a b m w p z
  have hc(p:B):Continuous (f p):=(local_cont _ _ _ _ _).star.mul (local_cont _ _ _ _ _)
  have ea(p:B):(∫g:PairSpace,f p (g m) ∂commonH)=∫g,∫h,f p (g,h) ∂H ∂H:=by
    rw [integral_comp_eval (μ:=fun _:Fin 3=>pairH) (i:=m) (f:=f p) (hc p).aestronglyMeasurable]
    exact integral_prod (f p) ((hc p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (∑p:B,∫g:PairSpace,f p (g m) ∂commonH)=_
  simp_rw [ea];unfold bilinear
  apply Eq.symm; apply integral_finsetSum
  intro p _
  exact ((hc p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
theorem separated (a b:ℝ)(v w:B→ℂ):
    commonGram a b v w=∑m:Fin 3,bilinear (both a b m v) (both a b m w):=by
  let f (p:B)(m t:Fin 3)(g:PairSpace):ℂ:=star (localWave a b m v p (g m))*localWave a b t w p (g t)
  have hc(p m t):Continuous (f p m t):=((local_cont a b m v p).comp (continuous_apply m)).star.mul
    ((local_cont a b t w p).comp (continuous_apply t))
  have int {F:PairSpace→ℂ} (h:Continuous F):Integrable F commonH:=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have point (p:B)(g:PairSpace):star (joined a b v g p)*joined a b w g p=∑m,∑t,f p m t g:=by
    simp only [joined,star_sum,Finset.sum_mul,Finset.mul_sum,f]; rw [Finset.sum_comm]
  have col(p:B)(m:Fin 3):(∫g,∑t,f p m t g ∂commonH)=∫g,f p m m g ∂commonH:=by
    rw [integral_finsetSum univ (fun t _=>int (hc p m t))]
    exact sum_eq_single m (fun t _ h=>off_diag a b m t h.symm v w p) (by simp)
  unfold commonGram;simp_rw [point]
  calc
    _=∑p:B,∑m:Fin 3,∫g,f p m m g ∂commonH:=by
      apply sum_congr rfl;intro p _
      rw [integral_finsetSum univ (fun m _=>int (continuous_finsetSum _ (fun t _=>hc p m t)))]
      simp only [col]
    _=_:=by rw [Finset.sum_comm];apply sum_congr rfl;intro m _;exact same_pair a b m v w
theorem gram60 (a b:ℝ)(v w:B→ℂ)(hw:gauss leg w):
    commonGram a b v w=((60*a^2*b^2:ℝ):ℂ)*(star v ⬝ᵥw):=(separated _ _ _ _).trans (coherent_three _ _ _ _ hw)
def closed (a b:ℝ)(w:B→ℂ)(h:PairSpace)(g:Dipole.G):ℂ:=Dipole.ψ witness (joined a b w h) g
theorem full_graph (a b:ℝ)(v w:B→ℂ)(hw:gauss leg w):
    (∫h,∫g,star (closed a b v h g)*closed a b w h g ∂Dipole.ρ ∂commonH)=
    ((60*a^2*b^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  have inner (h:PairSpace):(∫g,star (closed a b v h g)*closed a b w h g ∂Dipole.ρ)=star (joined a b v h) ⬝ᵥjoined a b w h:=by
    unfold closed;rw [Dipole.ψ_gram,valid_witness.2,one_mul]
  simp_rw [inner];rw [←gram60 a b v w hw]; unfold commonGram
  change (∫h,∑p:B,star (joined a b v h p)*joined a b w h p ∂commonH)=_
  apply integral_finsetSum;intro p _
  have c (r:B→ℂ):Continuous (fun g:PairSpace=>joined a b r g p):=continuous_finsetSum _
    (fun m _=>(local_cont a b m r p).comp (continuous_apply m))
  exact ((c v).star.mul (c w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
#print axioms same_pair
#print axioms gram60
#print axioms full_graph
end
end LQG.Canonical.SpecialLoop.Opposite
