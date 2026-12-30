import LQG.SpinFoam.RepairPrincipalMagneticFrame
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset LightlikePort Laplace Matrix
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

/-- Matrix coefficients of the original orthonormal minimal magnetic
subspaces of the full principal carrier. Row index is the second
endpoint, as in the native coherent CP¹ transfer convention. -/
def actualPrincipalCompression(n:ℕ)(γ:ℝ)(X Y:Frame):Matrix (MagIx n) (MagIx n) ℂ :=
  Matrix.of fun j i=>⟪translatedMagnetic n γ X i,translatedMagnetic n γ Y j⟫_ℂ

open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin Matrix Edge

lemma orbit_column_separates(n:ℕ)(f:MagIx n→ℂ)
    (h:∀g:SU2,∑i:MagIx n, D n g i 0*f i=0):∀j,f j=0:=by
  intro j
  have h0:(∫g:SU2,(∑i:MagIx n,D n g i 0*f i)*conj (D n g j 0) ∂H)=0:=by simp [h]
  simp only [Finset.sum_mul] at h0
  have hc(i:MagIx n):Continuous (fun g:SU2=>D n g i 0*f i*conj (D n g j 0)):=
    (((Dc n).matrix_elem i 0).mul continuous_const).mul (continuous_conj.comp ((Dc n).matrix_elem j 0))
  rw [integral_finsetSum univ (fun i _=>(hc i).integrable_of_hasCompactSupport (.of_compactSpace _))] at h0
  have he(i:MagIx n):(∫g:SU2,D n g i 0*f i*conj (D n g j 0) ∂H)=
      (if i=j then ((n:ℂ)+1)⁻¹ else 0)*f i:=by
    have hs:=schur_same (n:=n) i 0 j 0
    unfold moment at hs
    simp only [Complex.star_def] at hs
    have hf(g:SU2):D n g i 0*f i*conj (D n g j 0)=(D n g i 0*conj (D n g j 0))*f i:=by ring
    simp_rw [hf]
    rw [integral_mul_const,hs]
    simp
  simp_rw [he] at h0
  simp [ite_mul] at h0
  have hn:(n:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero n)
  exact h0.resolve_left hn

lemma conjugated_orbit_column_separates(n:ℕ)(f:MagIx n→ℂ)
    (h:∀g:SU2,∑i:MagIx n,conj (D n g i 0)*f i=0):∀j,f j=0:=by
  have H':∀g:SU2,∑i:MagIx n,D n g i 0*conj (f i)=0:=by
    intro g
    have e:=congrArg conj (h g)
    simpa only [map_sum,map_mul,conj_conj,map_zero] using e
  intro j
  have e:=congrArg conj (orbit_column_separates n (fun i=>conj (f i)) H' j)
  simpa only [conj_conj,map_zero] using e

lemma actual_compression_carrierPair(n:ℕ)(γ:ℝ)(X Y:Frame)(g h:SU2):
    carrierPair (actualPrincipalCompression n γ X Y) (coherentColumn n (ray g))
      (coherentColumn n (ray h)) =
      (((n:ℝ)+1)/Real.pi:ℝ) *
      ⟪principalSeries (n:ℤ) (γ*((n:ℝ)/2)) (mirrorFrame X)
          (coherentVector n (γ*((n:ℝ)/2)) (ray g) (ray_unit g)),
        principalSeries (n:ℤ) (γ*((n:ℝ)/2)) (mirrorFrame Y)
          (coherentVector n (γ*((n:ℝ)/2)) (ray h) (ray_unit h))⟫_ℂ :=by
  let p:=γ*((n:ℝ)/2)
  let C:=Real.sqrt (((n:ℝ)+1)/Real.pi)
  let x:=principalSeries (n:ℤ) p (mirrorFrame X)
    (coherentVector n p (ray g) (ray_unit g))
  let y:=principalSeries (n:ℤ) p (mirrorFrame Y)
    (coherentVector n p (ray h) (ray_unit h))
  have hx:(C:ℂ) • x=∑i:MagIx n,conj (coherentColumn n (ray g) i) • translatedMagnetic n γ X i:=by
    have h:=congrArg (principalSeries (n:ℤ) p (mirrorFrame X)) (coherentWave_magnetic_expansion n p (ray g) (ray_unit g))
    simpa only [C,x,map_smul,map_sum,translatedMagnetic,p] using h
  have hy:(C:ℂ) • y=∑j:MagIx n,conj (coherentColumn n (ray h) j) • translatedMagnetic n γ Y j:=by
    have hh:=congrArg (principalSeries (n:ℤ) p (mirrorFrame Y)) (coherentWave_magnetic_expansion n p (ray h) (ray_unit h))
    simpa only [C,y,map_smul,map_sum,translatedMagnetic,p] using hh
  change _=(((n:ℝ)+1)/Real.pi:ℝ)*⟪x,y⟫_ℂ
  have hC:((n:ℝ)+1)/Real.pi=C*C:=(Real.mul_self_sqrt (by positivity)).symm
  rw [hC,ofReal_mul]
  have eq:((C:ℂ)*(C:ℂ))*⟪x,y⟫_ℂ=⟪(C:ℂ) • x,(C:ℂ) • y⟫_ℂ:=by
    rw [inner_smul_left,inner_smul_right,conj_ofReal];ring
  rw [eq,hx,hy]
  unfold carrierPair actualPrincipalCompression dotProduct
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.star_apply,Complex.star_def,Finset.mul_sum,inner_sum,sum_inner,inner_smul_left,inner_smul_right,conj_conj]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

#print axioms orbit_column_separates
#print axioms actual_compression_carrierPair


lemma carrierPair_separates(n:ℕ)(A B:Matrix (MagIx n) (MagIx n) ℂ)
    (h:∀g t:SU2,carrierPair A (coherentColumn n (ray g)) (coherentColumn n (ray t))=
      carrierPair B (coherentColumn n (ray g)) (coherentColumn n (ray t))):A=B:=by
  ext j i
  have hrow(g:SU2)(r:MagIx n):
      (A*ᵥcoherentColumn n (ray g)) r=(B*ᵥcoherentColumn n (ray g)) r:=by
    let f(r:MagIx n):ℂ:=(A*ᵥcoherentColumn n (ray g)) r-(B*ᵥcoherentColumn n (ray g)) r
    have H(t:SU2):(∑k:MagIx n,conj (D n t k 0)*f k)=0:=by
      have e:=h g t
      unfold carrierPair dotProduct at e
      simp only [Pi.star_apply,Complex.star_def,←highest_column] at e
      unfold f
      simp only [mul_sub,sum_sub_distrib,e,sub_self]
    exact sub_eq_zero.mp (conjugated_orbit_column_separates n f H r)
  let f(k:MagIx n):ℂ:=A j k-B j k
  have H(g:SU2):(∑k:MagIx n,D n g k 0*f k)=0:=by
    have e:=hrow g j
    unfold Matrix.mulVec dotProduct at e
    simp only [←highest_column] at e
    have he(k:MagIx n):D n g k 0*f k=A j k*D n g k 0-B j k*D n g k 0:=by unfold f;ring
    simp_rw [he]
    rw [sum_sub_distrib,e,sub_self]
  exact sub_eq_zero.mp (orbit_column_separates n f H i)

/-- Genuine complete minimal-K magnetic compression of the original
full principal L² representation equals the already certified physical
Cartan carrier, at every pair of Lorentz frames, not just coherently
sampled boundary rays. -/
theorem actual_principal_compression(n:ℕ)(γ:ℝ)(X Y:Frame)(u v:SU2compact)(r:ℝ)
    (h:X⁻¹*Y=embed u*cartanFrame (2*r)*embed v):
    actualPrincipalCompression n γ X Y=rotatedCarrier γ r n u v:=by
  apply carrierPair_separates
  intro g t
  rw [actual_compression_carrierPair]
  have hv:=coherent_face_as_inner n γ X Y (ray g) (reverseRay (ray t)) (ray_unit g) (reverse_is_unit (ray_unit t))
  -- The reversed physical ray is exactly the dual used in the native
  -- coherent face. The proof argument is irrelevant to the L² vector.
  simp only [dual_inv] at hv
  rw [←hv]
  have hg:=rotated_carrier_generates γ n X Y u v r h (ray_unit g) (reverse_is_unit (ray_unit t))
  simp only [dual_inv] at hg
  push_cast
  have hp:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
  apply (mul_right_inj' hp).mp
  calc
    _ = ((n:ℂ)+1)*(∫z:ℂ,chartDensity γ n X Y (ray g) (reverseRay (ray t)) z) := by field_simp
    _ = _ := hg

#print axioms actual_principal_compression


end
end LQG.SpinFoam.Magnetic
