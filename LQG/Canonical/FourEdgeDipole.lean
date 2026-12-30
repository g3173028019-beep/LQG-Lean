import LQG.Canonical.SpecialLoopGauge
import LQG.Kinematics.SpinNetworkHaar
/-! An actual two-node four-edge dipole with all physical spin-½
edge holonomies. The graph contraction is a complex scalar wave on
SU(2)^4. Schur Haar integration removes the spectator and gives the
exact magnetic inner product, including the factor four. -/
namespace LQG.Canonical.SpecialLoop.Dipole
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B n)
open LQG.Geometry.OrientedVertex (tensor tensor_mul)
open LQG.Geometry.VertexGaugeFlow (net)
abbrev G:=Fin 4→SU2
abbrev ρ : Measure G:=Measure.pi fun _=>H
abbrev Ind:=B×B
def tag (p:Ind) (i:Fin 4):Spin.Label:=⟨1,p.1 i,p.2 i⟩
theorem tag_injective:Function.Injective tag:=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hh(i:Fin 4):a i=c i ∧ b i=d i:=by
    simpa [tag,Spin.Label.mk.injEq] using congrFun h i
  exact Prod.ext (funext (fun i=>(hh i).1)) (funext (fun i=>(hh i).2))
def U(g:G):Matrix B B ℂ:=tensor n (fun i=>(g i).val)
def basis (p:Ind) (g:G):ℂ:=4*U g p.1 p.2
theorem basis_cont (p:Ind):Continuous (basis p):=by
  apply continuous_const.mul
  change Continuous (fun g:G=>∏i:Fin 4,(g i).val (p.1 i) (p.2 i))
  apply continuous_finsetProd;intro i _
  exact (continuous_subtypeVal.matrix_elem _ _).comp (continuous_apply i)
theorem spin_coeff (p:Ind) (g:G):Spin.tensorCoefficient (tag p) g=U g p.1 p.2:=by
  unfold Spin.tensorCoefficient Spin.coefficient Spin.D U tensor
  apply prod_congr rfl;intro i _
  change Lightlike.SU2.spinMat 1 (g i).val (p.1 i) (p.2 i)=_
  rw [fundamental]
theorem basis_gram (p q:Ind):(∫g,star (basis p g)*basis q g ∂ρ)=if p=q then (1:ℂ) else 0:=by
  have hh:=Spin.graph_schur (tag q) (tag p)
  simp only [spin_coeff] at hh
  have e(g:G):star (basis p g)*basis q g=16*(U g q.1 q.2*star (U g p.1 p.2)):=by
    simp only [basis,star_mul,star_ofNat];ring
  simp_rw [e];rw [integral_const_mul]
  by_cases h:p=q
  · subst q;rw [if_pos rfl];rw [if_pos rfl] at hh
    change (∫g, U g p.1 p.2*star (U g p.1 p.2) ∂ρ)=_ at hh
    rw [hh];norm_num [tag]
  · have hn:tag q≠tag p:=fun x=>h (tag_injective x).symm
    rw [if_neg hn] at hh;rw [if_neg h];simp only [graphHaar] at hh;rw [hh,mul_zero]
def coeff (z w:B→ℂ) (p:Ind):ℂ:=star (z p.1)*w p.2
def ψ (z w:B→ℂ) (g:G):ℂ:=4*(star z ⬝ᵥ (U g*ᵥw))
theorem expansion (z w:B→ℂ) (g:G):ψ z w g=∑p:Ind,coeff z w p*basis p g:=by
  simp only [ψ,mulVec,dotProduct,Pi.star_apply,coeff,basis,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem ψ_gram (x y w v:B→ℂ):
    (∫g,star (ψ x w g)*ψ y v g ∂ρ)=(star y ⬝ᵥx)*(star w ⬝ᵥv):=by
  let f(p q:Ind)(g:G):ℂ:=(star (coeff x w p)*coeff y v q)*(star (basis p g)*basis q g)
  have hc(p q):Continuous (f p q):=continuous_const.mul ((basis_cont p).star.mul (basis_cont q))
  have int {F:G→ℂ} (h:Continuous F):Integrable F ρ:=h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have shape(g:G):star (ψ x w g)*ψ y v g=∑p,∑q,f p q g:=by
    rw [expansion,expansion]
    simp only [star_sum,star_mul,sum_mul,mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;unfold f;ring
  simp_rw [shape]
  rw [integral_finsetSum univ (fun p _=>int (continuous_finsetSum _ (fun q _=>hc p q)))]
  have col(p:Ind):(∫g,∑q,f p q g ∂ρ)=star (coeff x w p)*coeff y v p:=by
    rw [integral_finsetSum univ (fun q _=>int (hc p q))]
    dsimp only [f];simp only [integral_const_mul,basis_gram,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq];simp
  rw [Finset.sum_congr rfl (fun p _=>col p),Fintype.sum_prod_type]
  simp only [coeff,star_mul,star_star,dotProduct,Pi.star_apply]
  rw [Finset.sum_mul];apply sum_congr rfl;intro i _;rw [Finset.mul_sum];apply sum_congr rfl;intro j _;ring
#print axioms basis_gram
#print axioms ψ_gram
end
end LQG.Canonical.SpecialLoop.Dipole
