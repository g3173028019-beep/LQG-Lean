import LQG.Canonical.SixGraspIdentity
import LQG.Canonical.SpecialLoopProduct
/-! Genuine first incident column of the Euclidean creation plus
graph-preserving Lorentzian regularization, for a transverse half-spin
four-node and six fresh holonomies. The domain here consists of the
old, loop-independent states; this is not a truncation claimed invariant
under the full Hamiltonian, nor the last spectral square root. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.WedgeFlux LQG.Geometry.GeneralGraspCasimir
open LQG.Canonical.WedgeDynamics (leg)
abbrev Coeff:=Option Label→(B→ℂ)
def wave (a:Coeff) (g:Ω) (p:B):ℂ:=combination (fun i=>a i p) g
def graphGram (F G:Ω→B→ℂ):ℂ:=∑p,∫g,star (F g p)*G g p ∂μ
theorem wave_inner (a b:Coeff):graphGram (wave a) (wave b)=∑i,star (a i) ⬝ᵥ b i:=by
  unfold graphGram wave
  simp_rw [first_layer_plancherel]
  rw [Finset.sum_comm];rfl
def modes (L:Mat B) (e:ℂ) (w:B→ℂ):Coeff
| none=>L*ᵥw
| some (d,k)=>e •(hands (wi d) (wj d) k*ᵥw)
def vertex (L:Mat B) (e:ℂ) (w:B→ℂ):Ω→B→ℂ:=wave (modes L e w)
theorem hands_gram (i j:Fin 4) (hi:i≠j) (v w:B→ℂ):
    (∑k,star (hands i j k*ᵥv) ⬝ᵥ (hands i j k*ᵥw))=star v ⬝ᵥ (normSquared n i j*ᵥw):=by
  have h (k:Fin 3):(hands i j k)ᴴ=hands i j k:=
    cross_herm _ _ (legs_herm n i) (legs_herm n j) (legs_commute n i j hi) _
  simp only [star_mulVec,h,←dotProduct_mulVec,mulVec_mulVec,Fin.sum_univ_three]
  simp only [normSquared,cas,dot,add_mulVec,dotProduct_add];rfl
theorem six_gram (v w:B→ℂ) (hw:gauss leg w):
    (∑s:Label,star (hands (wi s.1) (wj s.1) s.2*ᵥv) ⬝ᵥ (hands (wi s.1) (wj s.1) s.2*ᵥw))=
    3*(star v ⬝ᵥw):=by
  rw [Fintype.sum_prod_type];simp_rw [hands_gram _ _ (distinctEnds _) v w]
  rw [←dotProduct_sum,six_hand_frame w hw,dotProduct_smul,smul_eq_mul]
theorem rescale_pair (x y:B→ℂ) (e f:ℂ):star (e •x) ⬝ᵥ(f •y)=(star e*f)*(star x ⬝ᵥy):=by
  simp only [dotProduct,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;ring
theorem total_gram (K L:Mat B) (e f:ℂ) (v w:B→ℂ) (hw:gauss leg w):
    graphGram (vertex K e v) (vertex L f w)=star (K*ᵥv) ⬝ᵥ (L*ᵥw)+3*(star e*f)*(star v ⬝ᵥw):=by
  rw [vertex,vertex,wave_inner,Fintype.sum_option]
  simp only [modes,rescale_pair,←Finset.mul_sum,six_gram v w hw];ring
theorem vacuum_matrix (L:Mat B) (e:ℂ) (v w:B→ℂ) (hw:gauss leg w):
    graphGram (vertex 1 0 v) (vertex L e w)=star v ⬝ᵥ (L*ᵥw):=by
  rw [total_gram _ _ _ _ _ _ hw];simp
#print axioms wave_inner
#print axioms total_gram
#print axioms vacuum_matrix
end
end LQG.Canonical.SpecialLoop
