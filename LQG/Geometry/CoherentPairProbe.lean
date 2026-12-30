import LQG.Geometry.CoherentHaarNorm
import LQG.SpinFoam.BivalentSinglet

namespace LQG.Geometry.CoherentPairProbe
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic
open LQG.SpinFoam (herm act areaDet)
open LQG.Geometry.CoherentHaarNorm
open scoped ComplexConjugate
local instance pairProbability : IsProbabilityMeasure (graphHaar Bool) := by unfold graphHaar;infer_instance

def pairIndex : Fin 4→Bool := ![false,false,true,true]
def pairDir (u:Directions) (g:Bool→SU2) : Directions := fun i=>g (pairIndex i)*u i

theorem pairDir_cont (u:Directions) : Continuous (pairDir u) := by
  apply continuous_pi
  intro i
  exact (continuous_apply (pairIndex i)).mul continuous_const

def probe (a b:ℕ) (u:Directions) : Ix (pairedSpins a b)→ℂ := fun p=>
  ∫ g:Bool→SU2,coherentBasis (pairedSpins a b) (pairDir u g) p ∂graphHaar Bool

theorem probe_cont (a b:ℕ) (u:Directions) (p:Ix (pairedSpins a b)) :
    Continuous (fun g:Bool→SU2=>coherentBasis (pairedSpins a b) (pairDir u g) p) :=
  (basis_cont _ p).comp (pairDir_cont u)

theorem probe_fixed (a b:ℕ) (u:Directions) (h:SU2) : action (pairedSpins a b) h*ᵥprobe a b u=probe a b u := by
  let s:=pairedSpins a b
  letI : Measure.IsMulLeftInvariant (graphHaar Bool) := by unfold graphHaar;infer_instance
  funext p
  change (∑ q:Ix s,action s h p q*(∫ g:Bool→SU2,coherentBasis s (pairDir u g) q ∂graphHaar Bool))=_
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun q g=>action s h p q*coherentBasis s (pairDir u g) q) univ
    (fun q _=>((continuous_const.mul (probe_cont a b u q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  have he (g:Bool→SU2) : (∑ q:Ix s,action s h p q*coherentBasis s (pairDir u g) q)=
      coherentBasis s (pairDir u ((fun _=>h)*g)) p := by
    have hh:=congrFun (action_coherent s (pairDir u g) h) p
    have hd : (fun i=>h*pairDir u g i)=pairDir u ((fun _=>h)*g) := by
      funext i; simp [pairDir,mul_assoc]
    rw [hd] at hh
    exact hh
  simp_rw [he]
  exact integral_mul_left_eq_self (μ:=graphHaar Bool) (fun g=>coherentBasis s (pairDir u g) p) (fun _=>h)

theorem probe_projection (a b:ℕ) (u:Directions) : edgeProjector (pairedSpins a b)*ᵥprobe a b u=probe a b u :=
  (invariant_iff _ _).mpr (probe_fixed a b u)

theorem probe_overlap_integral (a b:ℕ) (u:Directions) :
    star (coherentBasis (pairedSpins a b) u) ⬝ᵥ probe a b u=
    ∫ g:Bool→SU2,∏ i,herm (ray (u i)) (ray (pairDir u g i))^((pairedSpins a b) i) ∂graphHaar Bool := by
  let s:=pairedSpins a b
  change (∑ p:Ix s,star (coherentBasis s u p)*(∫ g:Bool→SU2,coherentBasis s (pairDir u g) p ∂graphHaar Bool))=_
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun p g=>star (coherentBasis s u p)*coherentBasis s (pairDir u g) p) univ
    (fun p _=>((continuous_const.mul (probe_cont a b u p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  apply integral_congr_ae
  filter_upwards [] with g
  exact basis_overlap s u (pairDir u g)

def pairInt (n:ℕ) (u v:SU2) : ℂ := ∫ g:SU2,herm (ray u) (act g.val (ray u))^n*herm (ray v) (act g.val (ray v))^n ∂H

def pairFun (a b:ℕ) (u:Directions) (k:Bool) (g:SU2) : ℂ :=
  if k then herm (ray (u 2)) (act g.val (ray (u 2)))^b*herm (ray (u 3)) (act g.val (ray (u 3)))^b
  else herm (ray (u 0)) (act g.val (ray (u 0)))^a*herm (ray (u 1)) (act g.val (ray (u 1)))^a

theorem split_overlap (a b:ℕ) (u:Directions) (g:Bool→SU2) :
    (∏ i,herm (ray (u i)) (ray (pairDir u g i))^((pairedSpins a b) i))=∏ k:Bool,pairFun a b u k (g k) := by
  rw [Fin.prod_univ_four,Fintype.prod_bool]
  simp [pairedSpins,pairDir,pairIndex,pairFun,ray_mul] <;> ring

theorem probe_overlap (a b:ℕ) (u:Directions) :
    star (coherentBasis (pairedSpins a b) u) ⬝ᵥ probe a b u=pairInt a (u 0) (u 1)*pairInt b (u 2) (u 3) := by
  rw [probe_overlap_integral]
  simp_rw [split_overlap]
  unfold graphHaar
  rw [integral_fintype_prod_eq_prod,Fintype.prod_bool]
  simp [pairFun,pairInt] <;> ring

theorem pairInt_exact (n:ℕ) (u v:SU2) : ((n:ℂ)+1)*pairInt n u v=
    (conj (areaDet (ray u) (ray v))*areaDet (ray u) (ray v))^n :=
  paired_singlet n (ray_unit u) (ray_unit v) (ray_unit u) (ray_unit v)

theorem pairInt_nonzero (n:ℕ) (u v:SU2) (hdet:areaDet (ray u) (ray v)≠0) : pairInt n u v≠0 := by
  intro h
  have hc : conj (areaDet (ray u) (ray v))≠0 := by
    intro h0;apply hdet
    simpa only [conj_conj,map_zero] using congrArg (starRingEnd ℂ) h0
  have he:=pairInt_exact n u v
  rw [h,mul_zero] at he
  exact (pow_ne_zero _ (mul_ne_zero hc hdet)) he.symm

/-- Actual projected four-leg vector is nonzero even away from the
 paired-antipodal degenerate family. Only the two explicit singlet
 contractions need survive. No stationary-phase assumption enters. -/
theorem nonzero_of_det (a b:ℕ) (u:Directions)
    (h01:areaDet (ray (u 0)) (ray (u 1))≠0) (h23:areaDet (ray (u 2)) (ray (u 3))≠0) :
    packet (pairedSpins a b) u≠0 := by
  intro h
  have hO : star (packet (pairedSpins a b) u) ⬝ᵥ probe a b u=
      star (coherentBasis (pairedSpins a b) u) ⬝ᵥ probe a b u := by
    rw [packet,star_mulVec,←dotProduct_mulVec,LQG.SpinFoam.Edge.selfAdjoint,probe_projection]
  rw [h,star_zero,zero_dotProduct,probe_overlap] at hO
  exact (mul_ne_zero (pairInt_nonzero a (u 0) (u 1) h01) (pairInt_nonzero b (u 2) (u 3) h23)) hO.symm

#print axioms probe_fixed
#print axioms probe_overlap
#print axioms pairInt_exact
#print axioms nonzero_of_det
end
end LQG.Geometry.CoherentPairProbe
