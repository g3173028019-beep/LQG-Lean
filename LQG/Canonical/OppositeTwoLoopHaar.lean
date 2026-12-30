import LQG.Canonical.OppositeGaussChannels
import LQG.Canonical.UntouchedGrasp
/-! For two opposite old wedges, order is not an observable mark:
there are two paths to exactly the same pair of loops. Each inverse
orientation doubles its first-order coefficient, while the two birth
orders double its amplitude once more. Their coherent contribution
cannot be recovered by summing labelled path probabilities. -/
namespace LQG.Canonical.SpecialLoop.Opposite
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Geometry.ALFinite (gauss)
open LQG.Geometry.WedgeFlux (normSquared)
open LQG.Canonical.WedgeDynamics (leg)
def bilinear (f y:SU2→SU2→B→ℂ):ℂ:=∫g,∑p:B,∫h,star (f g h p)*y g h p ∂H ∂H
theorem mixed {i j k l:Fin 4} (hx:Apart i j k l) (v w:B→ℂ):
    bilinear (before i j k l v) (before i j k l w)=
    star v ⬝ᵥ(normSquared n i j*ᵥ(normSquared n k l*ᵥw)):=by
  have m(g:SU2):normSquared n k l*ᵥgrow i j w g=grow i j (normSquared n k l*ᵥw) g:=by
    have recast (u:B→ℂ):grow i j u g=loopOp i j g*ᵥu:=funext (fun p=>(acts _ _ _ _ _).symm)
    simp only [recast,mulVec_mulVec];rw [norm_comm hx]
  have inner (g:SU2):(∑p:B,∫h,star (before i j k l v g h p)*before i j k l w g h p ∂H)=
    star (grow i j v g) ⬝ᵥgrow i j (normSquared n k l*ᵥw) g:=by
    change childGram (grow k l _) (grow k l _)=_
    rw [actual_gram _ _ hx.kl,m]
  have cont(u:B→ℂ)(p:B):Continuous (fun g=>grow i j u g p):=synth_cont _ _ loop_cont
  unfold bilinear;simp_rw [inner];unfold dotProduct; simp only [Pi.star_apply]
  rw [integral_finsetSum (f:=fun p g=>star (grow i j v g p)*grow i j (normSquared n k l*ᵥw) g p) univ
    (fun p _=>intc ((cont _ _).star.mul (cont _ _)))]
  exact actual_gram i j hx.ij v _
def both (a b:ℝ) (m:Fin 3) (w:B→ℂ) (g h:SU2) (p:B):ℂ:=
  (4*a*b:ℝ)*(before 0 (jn m) (kn m) (ln m) w g h p+before (kn m) (ln m) 0 (jn m) w h g p)
theorem coherent (a b:ℝ) (m:Fin 3) (w:B→ℂ) (g h:SU2) (p:B):
    both a b m w g h p=(8*a*b:ℝ)*before 0 (jn m) (kn m) (ln m) w g h p:=by
  rw [both,←same_order (opposed m) w g h];push_cast;ring
theorem matching (a b:ℝ) (m:Fin 3) (v w:B→ℂ):
    bilinear (both a b m v) (both a b m w)=((64*a^2*b^2:ℝ):ℂ)*
      (star v ⬝ᵥ(normSquared n 0 (jn m)*ᵥ(normSquared n (kn m) (ln m)*ᵥw))):=by
  let f:=before 0 (jn m) (kn m) (ln m) v
  let t:=before 0 (jn m) (kn m) (ln m) w
  have eq(g h:SU2)(p:B):star (both a b m v g h p)*both a b m w g h p=
      ((64*a^2*b^2:ℝ):ℂ)*(star (f g h p)*t g h p):=by
    have hc:star ((8*a*b:ℝ):ℂ)=((8*a*b:ℝ):ℂ):=Complex.conj_ofReal _
    rw [coherent,coherent,star_mul,hc]; dsimp only [f,t]; push_cast; ring
  calc
    _=((64*a^2*b^2:ℝ):ℂ)*bilinear f t:=by
      unfold bilinear;simp only [eq,integral_const_mul,←Finset.mul_sum]
    _=_:=by rw [show bilinear f t=_ from mixed (opposed m) v w]
theorem coherent_three (a b:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    (∑m:Fin 3,bilinear (both a b m v) (both a b m w))=((60*a^2*b^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  simp only [matching,←Finset.mul_sum,←dotProduct_sum,three_matchings _ hw,dotProduct_smul,smul_eq_mul]
  push_cast;ring
#print axioms mixed
#print axioms coherent
#print axioms coherent_three
end
end LQG.Canonical.SpecialLoop.Opposite
