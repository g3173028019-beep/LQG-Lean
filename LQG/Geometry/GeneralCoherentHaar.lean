import LQG.Geometry.HighValenceRealHaar
import LQG.SpinFoam.BoundaryCoherentBasis
namespace LQG.Geometry.GeneralCoherentHaar
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam (herm)
open LQG.SpinFoam.Edge (ray magnetic_overlap highest inverse_entry)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.VertexGaugeFlow (net)
open LQG.Geometry.HighValenceHaarRank (allProjector fixed_projection fixedSpace)
open LQG.Geometry.HighValenceRealHaar (P_herm P_idem)
open LQG.Geometry.VertexJointGaussRank (P_entry net_cont)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def coherent (s:ι→ℕ) (u:ι→SU2) : SpinBasis s→ℂ := fun p=>∏i,D (s i) (u i) (p i) 0

theorem action_coherent (s:ι→ℕ) (u:ι→SU2) (g:SU2) : net s g*ᵥcoherent s u=coherent s (fun i=>g*u i) := by
  funext p
  change (∑q:SpinBasis s,(∏i,D (s i) g (p i) (q i))*(∏i,D (s i) (u i) (q i) 0))=∏i,D (s i) (g*u i) (p i) 0
  simp only [←prod_mul_distrib,Dmul,Matrix.mul_apply]
  exact (Fintype.prod_sum (fun (i:ι) (q:Fin (s i+1))=>D (s i) g (p i) q*D (s i) (u i) q 0)).symm

theorem basis_overlap (s:ι→ℕ) (u v:ι→SU2) : star (coherent s u) ⬝ᵥ coherent s v=∏i,herm (ray (u i)) (ray (v i))^(s i) := by
  change (∑p:SpinBasis s,star (∏i,D (s i) (u i) (p i) 0)*(∏i,D (s i) (v i) (p i) 0))=_
  simp only [star_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i:ι) (p:Fin (s i+1))=>star (D (s i) (u i) p 0)*D (s i) (v i) p 0)]
  apply prod_congr rfl
  intro i _
  exact (magnetic_overlap (s i) (u i) (v i)).symm

def kernel (s:ι→ℕ) (u:ι→SU2) (g:SU2) : ℂ := ∏i,D (s i) ((u i)⁻¹*(g*u i)) 0 0

theorem kernel_overlap (s:ι→ℕ) (u:ι→SU2) (g:SU2) : kernel s u g=∏i,herm (ray (u i)) (ray (g*u i))^(s i) := by
  unfold kernel;apply prod_congr rfl;intro i _;rw [highest,inverse_entry]

theorem kernel_cont (s:ι→ℕ) (u:ι→SU2) : Continuous (kernel s u) := by
  unfold kernel
  exact continuous_finsetProd _ (fun i _=>((Dc (s i)).matrix_elem 0 0).comp (continuous_const.mul (continuous_id.mul continuous_const)))

theorem projected_expectation (s:ι→ℕ) (v:SpinBasis s→ℂ) : star v ⬝ᵥ (allProjector s*ᵥv)=∫g:SU2,star v ⬝ᵥ(net s g*ᵥv) ∂H := by
  change (∑p:SpinBasis s,star (v p)*(∑q:SpinBasis s,allProjector s p q*v q))=∫g:SU2,∑p:SpinBasis s,star (v p)*(∑q:SpinBasis s,net s g p q*v q) ∂H
  simp only [P_entry,Finset.mul_sum]
  have hc (p q:SpinBasis s) : Integrable (fun g:SU2=>star (v p)*(net s g p q*v q)) H := (continuous_const.mul ((net_cont s p q).mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum (f:=fun p g=>∑q:SpinBasis s,star (v p)*(net s g p q*v q)) univ (fun p _=>integrable_finsetSum _ (fun q _=>hc p q))]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum (f:=fun q g=>star (v p)*(net s g p q*v q)) univ (fun q _=>hc p q)]
  simp only [integral_const_mul,integral_mul_const]

def packet (s:ι→ℕ) (u:ι→SU2) := allProjector s*ᵥcoherent s u

theorem packet_fixed (s:ι→ℕ) (u:ι→SU2) : packet s u∈fixedSpace s := (fixed_projection s).map_mem _

theorem packet_norm (s:ι→ℕ) (u:ι→SU2) : star (packet s u) ⬝ᵥpacket s u=∫g:SU2,kernel s u g ∂H := by
  unfold packet
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,P_herm,P_idem,projected_expectation]
  apply integral_congr_ae
  filter_upwards [] with g
  rw [action_coherent,basis_overlap,←kernel_overlap]

#print axioms packet_norm
#print axioms packet_fixed
end
end LQG.Geometry.GeneralCoherentHaar
