import LQG.Geometry.CoherentPairProbe
import LQG.Geometry.NondegenerateCoherentTetra

namespace LQG.Geometry.CoherentNormBound
noncomputable section
open Matrix Finset Complex MeasureTheory
open scoped MatrixOrder ComplexOrder ComplexConjugate
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge
open LQG.SpinFoam (areaDet herm unitRay sizeSq sizeSq_nonneg)
open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.CoherentPairProbe
open LQG.Geometry.NondegenerateCoherentTetra (dirs ray_exact rays raw raw_det01 raw_det23 scale_det)
open LQG.Geometry.OrientedVertex (tensor tensor_star)

local instance pairProbability : IsProbabilityMeasure (graphHaar Bool) := by unfold graphHaar;infer_instance

def pairAction (s:Spins) (g:Bool→SU2) : Operators s := tensor s (fun i=>D (s i) (g (pairIndex i)))

theorem pair_action_coherent (s:Spins) (u:Directions) (g:Bool→SU2) :
    pairAction s g*ᵥcoherentBasis s u=coherentBasis s (pairDir u g) := by
  funext p
  change (∑ q:Ix s,(∏ i,D (s i) (g (pairIndex i)) (p i) (q i))*(∏ i,D (s i) (u i) (q i) 0))=
      ∏ i,D (s i) (g (pairIndex i)*u i) (p i) 0
  simp only [←prod_mul_distrib,Dmul,Matrix.mul_apply]
  exact (Fintype.prod_sum (fun (i:Fin 4) (q:Fin (s i+1))=>D (s i) (g (pairIndex i)) (p i) q*D (s i) (u i) q 0)).symm

theorem pair_action_inv (s:Spins) (g:Bool→SU2) : pairAction s g⁻¹=(pairAction s g)ᴴ := by
  have h (n:ℕ) (u:SU2) : D n u⁻¹=(D n u)ᴴ := by
    change (Lightlike.SU2.spinRep n u⁻¹).val=_
    rw [map_inv];rfl
  unfold pairAction
  rw [tensor_star]
  congr 1
  funext i
  exact h _ _

theorem pair_probe_fixed (a b:ℕ) (u:Directions) (h:Bool→SU2) : pairAction (pairedSpins a b) h*ᵥprobe a b u=probe a b u := by
  let s:=pairedSpins a b
  letI : Measure.IsMulLeftInvariant (graphHaar Bool) := by unfold graphHaar;infer_instance
  funext p
  change (∑ q:Ix s,pairAction s h p q*(∫ g:Bool→SU2,coherentBasis s (pairDir u g) q ∂graphHaar Bool))=_
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun q g=>pairAction s h p q*coherentBasis s (pairDir u g) q) univ
      (fun q _=>((continuous_const.mul (probe_cont a b u q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  have he (g:Bool→SU2) : (∑ q:Ix s,pairAction s h p q*coherentBasis s (pairDir u g) q)=coherentBasis s (pairDir u (h*g)) p := by
    have hh:=congrFun (pair_action_coherent s (pairDir u g) h) p
    have hd : pairDir (pairDir u g) h=pairDir u (h*g) := by funext i;simp [pairDir,mul_assoc]
    rw [hd] at hh
    exact hh
  simp_rw [he]
  exact integral_mul_left_eq_self (μ:=graphHaar Bool) (fun g=>coherentBasis s (pairDir u g) p) h

theorem probe_norm_inner (a b:ℕ) (u:Directions) :
    star (probe a b u) ⬝ᵥprobe a b u=star (probe a b u) ⬝ᵥcoherentBasis (pairedSpins a b) u := by
  let s:=pairedSpins a b
  change (∑ p:Ix s,star (probe a b u p)*(∫g:Bool→SU2,coherentBasis s (pairDir u g) p ∂graphHaar Bool))=_
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun p g=>star (probe a b u p)*coherentBasis s (pairDir u g) p) univ
      (fun p _=>((continuous_const.mul (probe_cont a b u p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  change (∫g:Bool→SU2,star (probe a b u) ⬝ᵥcoherentBasis s (pairDir u g) ∂graphHaar Bool)=_
  have he (g:Bool→SU2) : star (probe a b u) ⬝ᵥcoherentBasis s (pairDir u g)=star (probe a b u) ⬝ᵥcoherentBasis s u := by
    rw [←pair_action_coherent,dotProduct_mulVec]
    have hh:=congrArg star (pair_probe_fixed a b u g⁻¹)
    have hr : star (probe a b u) ᵥ*pairAction s g=star (probe a b u) := by
      simpa only [star_mulVec,pair_action_inv,conjTranspose_conjTranspose] using hh
    rw [hr]
  simp_rw [he]
  simp [s]

theorem probe_norm_overlap (a b:ℕ) (u:Directions) :
    star (probe a b u) ⬝ᵥprobe a b u=star (coherentBasis (pairedSpins a b) u) ⬝ᵥprobe a b u := by
  calc
    _ = star (star (probe a b u) ⬝ᵥprobe a b u) := star_dotProduct _ _
    _ = star (star (probe a b u) ⬝ᵥcoherentBasis (pairedSpins a b) u) := congrArg star (probe_norm_inner a b u)
    _ = _ := (star_dotProduct _ _).symm

theorem packet_cross (a b:ℕ) (u:Directions) :
    star (packet (pairedSpins a b) u) ⬝ᵥprobe a b u=star (probe a b u) ⬝ᵥprobe a b u := by
  rw [packet,star_mulVec,←dotProduct_mulVec,LQG.SpinFoam.Edge.selfAdjoint,probe_projection]
  exact (probe_norm_overlap a b u).symm

theorem packet_cross' (a b:ℕ) (u:Directions) :
    star (probe a b u) ⬝ᵥpacket (pairedSpins a b) u=star (probe a b u) ⬝ᵥprobe a b u := by
  calc
    _ = star (star (packet (pairedSpins a b) u) ⬝ᵥprobe a b u) := star_dotProduct _ _
    _ = star (star (probe a b u) ⬝ᵥprobe a b u) := congrArg star (packet_cross a b u)
    _ = _ := (star_dotProduct _ _).symm

theorem norm_lower (a b:ℕ) (u:Directions) :
    (star (probe a b u) ⬝ᵥprobe a b u).re≤(star (packet (pairedSpins a b) u) ⬝ᵥpacket (pairedSpins a b) u).re := by
  let x:=packet (pairedSpins a b) u
  let y:=probe a b u
  have h₁ : star x ⬝ᵥy=star y ⬝ᵥy := packet_cross a b u
  have h₂ : star y ⬝ᵥx=star y ⬝ᵥy := packet_cross' a b u
  have h : star (x-y) ⬝ᵥ(x-y)=star x ⬝ᵥx-star y ⬝ᵥy := by
    simp only [star_sub,sub_dotProduct,dotProduct_sub,h₁,h₂]
    ring
  have hp := dotProduct_star_self_nonneg (x-y)
  rw [h,sub_nonneg] at hp
  exact (Complex.le_def.mp hp).1

theorem pairInt_real (n:ℕ) (u v:SU2) : pairInt n u v=(((normSq (areaDet (ray u) (ray v)))^n/((n:ℝ)+1):ℝ):ℂ) := by
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast (by positivity:((n:ℝ)+1)≠0)
  apply (mul_left_cancel₀ hn)
  rw [pairInt_exact,←Complex.normSq_eq_conj_mul_self]
  push_cast
  field_simp

theorem general_bound (a b:ℕ) (u:Directions) :
    (normSq (areaDet (ray (u 0)) (ray (u 1))))^a/((a:ℝ)+1)*
    ((normSq (areaDet (ray (u 2)) (ray (u 3))))^b/((b:ℝ)+1)) ≤
    (star (packet (pairedSpins a b) u) ⬝ᵥpacket (pairedSpins a b) u).re := by
  have h:=norm_lower a b u
  rwa [probe_norm_overlap,probe_overlap,pairInt_real,pairInt_real,←Complex.ofReal_mul,Complex.ofReal_re] at h

theorem unit_weight (z:LQG.SpinFoam.Spinor) : normSq (↑((Real.sqrt (sizeSq z))⁻¹:ℝ):ℂ)=(sizeSq z)⁻¹ := by
  rw [normSq_ofReal,←sq,inv_pow,Real.sq_sqrt (sizeSq_nonneg _)]

theorem unit_det_norm (x y:LQG.SpinFoam.Spinor) :
    normSq (areaDet (unitRay x) (unitRay y))=normSq (areaDet x y)/(sizeSq x*sizeSq y) := by
  rw [unitRay,unitRay,scale_det,normSq_mul,normSq_mul,unit_weight,unit_weight,div_eq_mul_inv,mul_inv]
  ring

theorem explicit_det01 : normSq (areaDet (ray (dirs 0)) (ray (dirs 1)))=5/9 := by
  simp only [ray_exact,rays,unit_det_norm,raw_det01]
  norm_num [raw,sizeSq,normSq_apply,Complex.mul_re,Complex.mul_im]

theorem explicit_det23 : normSq (areaDet (ray (dirs 2)) (ray (dirs 3)))=5/9 := by
  simp only [ray_exact,rays,unit_det_norm,raw_det23]
  norm_num [raw,sizeSq,normSq_apply,Complex.mul_re,Complex.mul_im]

theorem nondegenerate_actual_lower (n:ℕ) :
    (25/81:ℝ)^n/((n:ℝ)+1)^2≤(star (packet (pairedSpins n n) dirs) ⬝ᵥpacket (pairedSpins n n) dirs).re := by
  have h:=general_bound n n dirs
  rw [explicit_det01,explicit_det23] at h
  calc
    _ = ((5/9:ℝ)^n/((n:ℝ)+1))*((5/9:ℝ)^n/((n:ℝ)+1)) := by rw [div_mul_div_comm,←mul_pow,pow_two];norm_num
    _ ≤ _ := h

#print axioms pair_probe_fixed
#print axioms norm_lower
#print axioms general_bound
#print axioms nondegenerate_actual_lower
end
end LQG.Geometry.CoherentNormBound
