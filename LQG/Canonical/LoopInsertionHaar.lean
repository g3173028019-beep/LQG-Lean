import LQG.Kinematics.FundamentalSchur
import LQG.Geometry.FundamentalSpinBridge
/-! For the genuine extra SU(2) holonomy of a special loop, the three
curvature readouts of AALM arXiv:1504.02068v1 (III.60), in the defining
spin-½ representation, have zero Haar mean and the exact Gram matrix I₃.
τ=−iσ/2, W²=−3/2. The normalization matters for a real graph-changing
Euclidean matrix element; this is not a small-loop classical expansion. -/
namespace LQG.Canonical.SpecialLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity (index)
abbrev IX:=Fin 2×Fin 2
def ax:Fin 3→Axis:=![.x,.y,.z]
def ent (p:IX) (g:SU2):ℂ:=g.val p.1 p.2
theorem cnt (p:IX):Continuous (ent p):=continuous_subtypeVal.matrix_elem _ _
theorem intc {f:SU2→ℂ} (h:Continuous f):Integrable f H:=h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def synth {J:Type} [Fintype J] (w:J→ℂ) (F:J→SU2→ℂ) (g:SU2):ℂ:=∑i,w i*F i g
theorem synth_cont {J:Type} [Fintype J] (w:J→ℂ) (F:J→SU2→ℂ) (hf:∀i,Continuous (F i)):
    Continuous (synth w F):=continuous_finsetSum _ (fun i _=>continuous_const.mul (hf i))
theorem synth_gram {J:Type} [Fintype J] (a b:J→ℂ) (F:J→SU2→ℂ) (hf:∀i,Continuous (F i)):
    (∫ g,star (synth a F g)*synth b F g ∂H)=
      ∑i,∑j,(star (a i)*b j)*(∫ g,star (F i g)*F j g ∂H):=by
  have h (g:SU2):star (synth a F g)*synth b F g=
      ∑i,∑j,(star (a i)*b j)*(star (F i g)*F j g):=by
    simp only [synth,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  simp_rw [h]
  let P(i j:J)(g:SU2):ℂ:=(star (a i)*b j)*(star (F i g)*F j g)
  have hc(i j:J):Continuous (P i j):=continuous_const.mul ((hf i).star.mul (hf j))
  rw [integral_finsetSum (f:=fun i g=>∑j,P i j g) univ (fun i _=>intc (continuous_finsetSum _ (fun j _=>hc i j)))]
  apply sum_congr rfl;intro i _
  rw [integral_finsetSum (f:=P i) univ (fun j _=>intc (hc i j))]
  dsimp only [P]
  simp only [integral_const_mul]
theorem gram_delta {J:Type} [Fintype J] [DecidableEq J] (a b:J→ℂ) (F:J→SU2→ℂ) (hf:∀i,Continuous (F i))
    (d:ℂ) (hh:∀i j,(∫g,star (F i g)*F j g ∂H)=if i=j then d else 0):
    (∫ g,star (synth a F g)*synth b F g ∂H)=∑i,star (a i)*b i*d:=by
  rw [synth_gram a b F hf];simp_rw [hh];simp [mul_ite]
theorem first (p:IX):(∫g,ent p g ∂H)=0:=by
  let z:=Lightlike.SU2.negOne
  have eq (g:SU2):ent p (z*g)= -ent p g:=by
    change (z.val*g.val) p.1 p.2= -g.val p.1 p.2
    simp [z,Lightlike.SU2.negOne_coe]
  have hh:=integral_mul_left_eq_self (μ:=H) (ent p) z
  simp_rw [eq] at hh;rw [integral_neg] at hh
  linear_combination (-1/2:ℂ)*hh
theorem second (p q:IX):(∫g,star (ent p g)*ent q g ∂H)=if p=q then (1/2:ℂ) else 0:=by
  rcases p with ⟨i,j⟩;rcases q with ⟨k,l⟩
  simpa [ent,fundamentalMoment] using fundamental_schur i j k l
def weights (k:Fin 3) (p:IX):ℂ:=2*Complex.I*half (index (ax k)) p.2 p.1
def hloop (k:Fin 3):SU2→ℂ:=synth (weights k) ent
theorem trace_normalization (k:Fin 3) (g:SU2):
    hloop k g= -2*(g.val*((-Complex.I) •half (index (ax k)))).trace:=by
  simp [hloop,synth,weights,ent,Fintype.sum_prod_type,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two];ring
theorem loop_cont (k:Fin 3):Continuous (hloop k):=synth_cont _ _ cnt
theorem loop_mean (k:Fin 3):(∫g,hloop k g ∂H)=0:=by
  unfold hloop synth
  rw [integral_finsetSum (f:=fun i g=>weights k i*ent i g) univ (fun i _=>intc (continuous_const.mul (cnt i)))]
  simp [integral_const_mul,first]
theorem loop_gram (i j:Fin 3):(∫g,star (hloop i g)*hloop j g ∂H)=if i=j then 1 else 0:=by
  rw [hloop,hloop,gram_delta _ _ _ cnt _ second]
  fin_cases i <;> fin_cases j <;>
    norm_num [weights,half,ax,index,Fintype.sum_prod_type,Fin.sum_univ_two,Complex.I_sq,map_ofNat] <;> ring_nf <;> norm_num [Complex.I_sq,map_ofNat] <;> ring
#print axioms trace_normalization
#print axioms loop_mean
#print axioms loop_gram
end
end LQG.Canonical.SpecialLoop
