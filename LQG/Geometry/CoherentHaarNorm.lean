import LQG.SpinFoam.BoundaryCoherentBasis
import LQG.Geometry.GaussBell

namespace LQG.Geometry.CoherentHaarNorm
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam (herm)
open LQG.SpinFoam.Edge
open LQG.Geometry.GaussBell (epsGroup eps_val)
open LQG.Geometry.SpinDual (epsilon)

theorem action_coherent (s:Spins) (u:Directions) (g:SU2) :
    action s g*ᵥcoherentBasis s u=coherentBasis s (fun i=>g*u i) := by
  funext p
  change (∑ q:Ix s,(∏ i,D (s i) g (p i) (q i))*(∏ i,D (s i) (u i) (q i) 0))=
    ∏ i,D (s i) (g*u i) (p i) 0
  simp only [←prod_mul_distrib,Dmul,Matrix.mul_apply]
  exact (Fintype.prod_sum (fun (i:Fin 4) (q:Fin (s i+1))=>D (s i) g (p i) q*D (s i) (u i) q 0)).symm

theorem basis_overlap (s:Spins) (u v:Directions) :
    star (coherentBasis s u) ⬝ᵥ coherentBasis s v=∏ i,herm (ray (u i)) (ray (v i))^(s i) := by
  change (∑ p:Ix s,star (∏ i,D (s i) (u i) (p i) 0)*(∏ i,D (s i) (v i) (p i) 0))=_
  simp only [star_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i:Fin 4) (p:Fin (s i+1))=>star (D (s i) (u i) p 0)*D (s i) (v i) p 0)]
  apply prod_congr rfl
  intro i _
  exact (magnetic_overlap (s i) (u i) (v i)).symm

def kernel (s:Spins) (u:Directions) (g:SU2) : ℂ := ∏ i,D (s i) ((u i)⁻¹*(g*u i)) 0 0

theorem kernel_overlap (s:Spins) (u:Directions) (g:SU2) : kernel s u g=∏ i,herm (ray (u i)) (ray (g*u i))^(s i) := by
  unfold kernel
  apply prod_congr rfl
  intro i _
  rw [highest,inverse_entry]

theorem kernel_cont (s:Spins) (u:Directions) : Continuous (kernel s u) := by
  unfold kernel
  exact continuous_finsetProd _ (fun i _=>((Dc (s i)).matrix_elem 0 0).comp (continuous_const.mul (continuous_id.mul continuous_const)))

theorem kernel_one (s:Spins) (u:Directions) : kernel s u 1=1 := by
  simp [kernel,highest,OneMemClass.coe_one,Matrix.one_apply]

theorem projected_expectation (s:Spins) (v:Ix s→ℂ) :
    star v ⬝ᵥ (edgeProjector s*ᵥv)=∫ g:SU2,star v ⬝ᵥ (action s g*ᵥv) ∂H := by
  change (∑ p:Ix s,star (v p)*(∑ q:Ix s,(∫ g:SU2,action s g p q ∂H)*v q))=
    ∫ g:SU2,∑ p:Ix s,star (v p)*(∑ q:Ix s,action s g p q*v q) ∂H
  simp only [Finset.mul_sum]
  have hc (p q:Ix s) : Integrable (fun g:SU2=>star (v p)*(action s g p q*v q)) H :=
    (continuous_const.mul ((action_cont s p q).mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum (f:=fun p g=>∑ q:Ix s,star (v p)*(action s g p q*v q)) univ
    (fun p _=>integrable_finsetSum _ (fun q _=>hc p q))]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum (f:=fun q g=>star (v p)*(action s g p q*v q)) univ (fun q _=>hc p q)]
  simp only [integral_const_mul,integral_mul_const]

theorem packet_norm_kernel (s:Spins) (u:Directions) :
    star (packet s u) ⬝ᵥ packet s u=∫ g:SU2,kernel s u g ∂H := by
  unfold packet
  rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,LQG.SpinFoam.Edge.selfAdjoint,idempotent,projected_expectation]
  apply integral_congr_ae
  filter_upwards [] with g
  rw [action_coherent,basis_overlap,←kernel_overlap]

theorem packet_norm_spinor (s:Spins) (u:Directions) :
    star (packet s u) ⬝ᵥ packet s u=∫ g:SU2,∏ i,herm (ray (u i)) (ray (g*u i))^(s i) ∂H := by
  simp_rw [←kernel_overlap]
  exact packet_norm_kernel s u

theorem eps_conjugate_entry (g:SU2) : (epsGroup⁻¹*g*epsGroup).val 0 0=star (g.val 0 0) := by
  change ((epsGroup.valᴴ*g.val*epsGroup.val) 0 0)=_
  rw [eps_val]
  have h := LQG.Continuum.MatrixClass.su2_apply_one_one g
  simp [epsilon,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  exact h

theorem partner_overlap (a:ℕ) (u g:SU2) :
    D a ((u*epsGroup)⁻¹*(g*(u*epsGroup))) 0 0=star (D a (u⁻¹*(g*u)) 0 0) := by
  have h : (u*epsGroup)⁻¹*(g*(u*epsGroup))=epsGroup⁻¹*(u⁻¹*(g*u))*epsGroup := by group
  simp only [h,highest,eps_conjugate_entry,star_pow]

def pairedSpins (a b:ℕ) : Spins := ![a,a,b,b]
def pairedDirs (u v:SU2) : Directions := ![u,u*epsGroup,v,v*epsGroup]

theorem paired_kernel (a b:ℕ) (u v g:SU2) :
    kernel (pairedSpins a b) (pairedDirs u v) g=
    ((normSq (D a (u⁻¹*(g*u)) 0 0)*normSq (D b (v⁻¹*(g*v)) 0 0):ℝ):ℂ) := by
  let A:=D a (u⁻¹*(g*u)) 0 0
  let B:=D b (v⁻¹*(g*v)) 0 0
  have sa0 : pairedSpins a b 0=a := rfl
  have sa1 : pairedSpins a b 1=a := rfl
  have sa2 : pairedSpins a b 2=b := rfl
  have sa3 : pairedSpins a b 3=b := rfl
  have du0 : pairedDirs u v 0=u := rfl
  have du1 : pairedDirs u v 1=u*epsGroup := rfl
  have du2 : pairedDirs u v 2=v := rfl
  have du3 : pairedDirs u v 3=v*epsGroup := rfl
  have h : kernel (pairedSpins a b) (pairedDirs u v) g=(A*star A)*(B*star B) := by
    simp only [kernel,Fin.prod_univ_four,du0,du1,du2,du3,partner_overlap]
    change A*star A*B*star B=(A*star A)*(B*star B)
    ring
  have hA : A*star A=(normSq A:ℂ) := by rw [Complex.normSq_eq_conj_mul_self]; exact mul_comm _ _
  have hB : B*star B=(normSq B:ℂ) := by rw [Complex.normSq_eq_conj_mul_self]; exact mul_comm _ _
  rw [h,hA,hB,←Complex.ofReal_mul]

theorem paired_positive (a b:ℕ) (u v:SU2) :
    0<(star (packet (pairedSpins a b) (pairedDirs u v)) ⬝ᵥ packet (pairedSpins a b) (pairedDirs u v)).re := by
  let s:=pairedSpins a b
  let w:=pairedDirs u v
  have hK:=kernel_cont s w
  have h : Integrable (kernel s w) H := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [packet_norm_kernel]
  change 0 < RCLike.re (∫ g:SU2,kernel s w g ∂H)
  rw [←integral_re h]
  apply integral_pos_of_integrable_nonneg_ne_zero (μ:=H) (x:=(1:SU2)) (Complex.continuous_re.comp hK) h.re
  · intro g
    change 0≤(kernel s w g).re
    rw [paired_kernel,Complex.ofReal_re]
    exact mul_nonneg (normSq_nonneg _) (normSq_nonneg _)
  · change (kernel s w 1).re≠0
    rw [kernel_one];norm_num

theorem paired_nonzero (a b:ℕ) (u v:SU2) : packet (pairedSpins a b) (pairedDirs u v)≠0 := by
  intro h
  have hp:=paired_positive a b u v
  rw [h,dotProduct_zero] at hp
  norm_num at hp

#print axioms packet_norm_kernel
#print axioms packet_norm_spinor
#print axioms paired_positive
#print axioms paired_nonzero
end
end LQG.Geometry.CoherentHaarNorm
