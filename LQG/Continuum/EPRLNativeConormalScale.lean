import LQG.Continuum.EPRLNativeConormalCompletion
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Exact determinant scale of the actual barycentric reconstruction,
and the uniform-dilation adjustment in the original bulk geometric pencil. -/
namespace LQG.Continuum.EPRLNativeConormalRigidity
noncomputable section
open LQG.Continuum.EPRLNativeWedgeDerivative Matrix
open scoped BigOperators Matrix Polynomial

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def nativeEdgeMatrix (f : Flag) : M4 := fun l j => edgeVector f j.succ l
def nativeNormalMatrix (f : Flag) : M4 := fun i l => covector f i.succ l
def edgeVelocityMatrix (dX : Fin 5 → Vec) : M4 := fun l j => dX j.succ l

theorem native_inverse_pair (f : Flag) (hf : f∈nativeFlags) :
    nativeNormalMatrix f * nativeEdgeMatrix f = 1 := by
  ext i j
  change pair (covector f i.succ) (edgeVector f j.succ)= (1:M4) i j
  rw [actual_dual_pair f hf]
  by_cases h:i=j
  · subst j; simp
  · simp [h,Matrix.one_apply]

theorem native_edge_det_ne_zero (f : Flag) (hf : f∈nativeFlags) :
    (nativeEdgeMatrix f).det ≠ 0 := by
  have h := congrArg Matrix.det (native_inverse_pair f hf)
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact fun hz=>by simp [hz] at h

private theorem det_identity_curve (M : M4) :
    HasDerivAt (fun t:ℝ => (1+t•M).det) (Matrix.trace M) 0 := by
  let P : Polynomial ℝ := Matrix.det (1+(Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)
  have h := P.hasDerivAt 0
  rw [show P.derivative.eval 0 = Matrix.trace M from Matrix.derivative_det_one_add_X_smul M] at h
  have he : (fun t:ℝ=>P.eval t) = fun t:ℝ => (1+t•M).det := by
    funext t
    unfold P
    rw [eval_det,matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    by_cases h:i=j <;> simp [h] <;> ring
  rw [he] at h
  exact h

/-- The scale factor in the actual geometric bivectors is proportional
 to the determinant of the four independent native edge vectors. -/
def geometricScale (f : Flag) (k : ℝ) (dX : Fin 5 → Vec) (t : ℝ) : ℝ :=
  k*((nativeEdgeMatrix f+t•edgeVelocityMatrix dX).det/(nativeEdgeMatrix f).det)

theorem geometricScale_zero (f : Flag) (hf : f∈nativeFlags) (k : ℝ) (dX : Fin 5 → Vec) :
    geometricScale f k dX 0=k := by
  simp [geometricScale,div_self (native_edge_det_ne_zero f hf)]

def scaleVelocity (f : Flag) (k : ℝ) (dX : Fin 5 → Vec) : ℝ :=
  k * Matrix.trace (nativeNormalMatrix f * edgeVelocityMatrix dX)

theorem geometricScale_first_jet (f : Flag) (hf : f∈nativeFlags) (k : ℝ) (dX : Fin 5 → Vec) :
    HasDerivAt (geometricScale f k dX) (scaleVelocity f k dX) 0 := by
  have hE := mul_eq_one_comm.mp (native_inverse_pair f hf)
  have he (t:ℝ) : nativeEdgeMatrix f+t•edgeVelocityMatrix dX=
      nativeEdgeMatrix f*(1+t•(nativeNormalMatrix f*edgeVelocityMatrix dX)) := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,hE,Matrix.one_mul]
  have heq : geometricScale f k dX = fun t:ℝ=>k*(1+t•(nativeNormalMatrix f*edgeVelocityMatrix dX)).det := by
    funext t
    rw [geometricScale,he,Matrix.det_mul]
    field_simp [native_edge_det_ne_zero f hf]
  rw [heq,scaleVelocity]
  exact (det_identity_curve (nativeNormalMatrix f*edgeVelocityMatrix dX)).const_mul k

def dilatedEdge (f : Flag) (dX : Fin 5 → Vec) (a : ℝ) (j : Fin 5) : Vec :=
  fun l=>dX j l+a*edgeVector f j l

def dilatedNormal (f : Flag) (D : Fin 5 → Vec) (a : ℝ) (i : Fin 5) : Vec :=
  fun l=>D i l-a*covector f i l

theorem scaleVelocity_dilated (f : Flag) (hf : f∈nativeFlags) (k a : ℝ) (dX : Fin 5 → Vec) :
    scaleVelocity f k (dilatedEdge f dX a)=scaleVelocity f k dX+4*a*k := by
  have he : edgeVelocityMatrix (dilatedEdge f dX a)=edgeVelocityMatrix dX+a•nativeEdgeMatrix f := rfl
  rw [scaleVelocity,scaleVelocity,he,Matrix.mul_add,Matrix.mul_smul,native_inverse_pair f hf,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
  norm_num <;> ring

def wedgeEntry (u v : Vec) (l m : Fin 4) : ℝ := u l*v m-u m*v l

def wedgeJet (f : Flag) (D : Fin 5 → Vec) (i j : Fin 5) (l m : Fin 4) : ℝ :=
  wedgeEntry (D i) (covector f j) l m+wedgeEntry (covector f i) (D j) l m

theorem wedgeJet_dilated (f : Flag) (D : Fin 5 → Vec) (a : ℝ) (i j : Fin 5) (l m : Fin 4) :
    wedgeJet f (dilatedNormal f D a) i j l m=wedgeJet f D i j l m-
      2*a*wedgeEntry (covector f i) (covector f j) l m := by
  simp [wedgeJet,dilatedNormal,wedgeEntry]
  ring

theorem dilated_inverse_pair (f : Flag) (hf : f∈nativeFlags) (dX D : Fin 5→Vec) (a : ℝ)
    (h : ∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) :
    ∀ i j,pair (covector f i) (dilatedEdge f dX a j)+pair (dilatedNormal f D a i) (edgeVector f j)=0 := by
  intro i j
  have h₀:=h i j
  unfold pair dilatedEdge dilatedNormal at *
  rw [←Finset.sum_add_distrib] at h₀ ⊢
  convert h₀ using 1
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- Exact physical first-order common scale adjustment, including the
 inverse-conormal velocities. Every unscaled physical coefficient dk
 is attained without adding a boundary mode. -/
theorem actual_dilation_adjusts_coefficient (f : Flag) (hf : f∈nativeFlags)
    (k dk : ℝ) (hk : k≠0) (dX D : Fin 5→Vec)
    (h : ∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) :
    ∃ dX' D' : Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX' j)+pair (D' i) (edgeVector f j)=0) ∧
      ∀ i j l m,scaleVelocity f k dX'*wedgeEntry (covector f i) (covector f j) l m+
        k*wedgeJet f D' i j l m=dk*wedgeEntry (covector f i) (covector f j) l m+
        k*wedgeJet f D i j l m := by
  let a:ℝ := (dk-scaleVelocity f k dX)/(2*k)
  refine ⟨dilatedEdge f dX a,dilatedNormal f D a,dilated_inverse_pair f hf dX D a h,?_⟩
  intro i j l m
  rw [scaleVelocity_dilated f hf,wedgeJet_dilated]
  have ha : 2*a*k=dk-scaleVelocity f k dX := by
    dsimp [a]
    field_simp [hk]
  calc
    _ = (scaleVelocity f k dX+2*a*k)*wedgeEntry (covector f i) (covector f j) l m+
          k*wedgeJet f D i j l m := by ring
    _ = _ := by rw [ha]; ring

/-- The correction of the signed relation weights is exactly the
 two conormal factors in the original physical wedge derivative. -/
theorem corrected_wedgeJet (f : Flag) (dN : Fin 5→Vec) (dw : Fin 5→ℝ)
    (i j : Fin 5) (l m : Fin 4) :
    wedgeJet f (correctedNormal f dN dw) i j l m = wedgeJet f dN i j l m+
      (dw i+dw j)*wedgeEntry (covector f i) (covector f j) l m := by
  simp [wedgeJet,wedgeEntry,correctedNormal]
  ring

def affineNormal (f : Flag) (D : Fin 5→Vec) (i : Fin 5) (t : ℝ) : Vec :=
  fun l=>covector f i l+t*D i l

/-- The original geometric bivector, before its fixed invertible
 Lorentz Hodge map, differentiated on the actual edge determinant
 and the inverse-normal first jet. -/
theorem actual_geometric_wedge_first_jet (f : Flag) (hf : f∈nativeFlags)
    (k : ℝ) (dX D : Fin 5→Vec) (i j : Fin 5) (l m : Fin 4) :
    HasDerivAt (fun t:ℝ=>geometricScale f k dX t*
      wedgeEntry (affineNormal f D i t) (affineNormal f D j t) l m)
      (scaleVelocity f k dX*wedgeEntry (covector f i) (covector f j) l m+
        k*wedgeJet f D i j l m) 0 := by
  have hN (i:Fin 5) (l:Fin 4) : HasDerivAt (fun t:ℝ=>affineNormal f D i t l) (D i l) 0 := by
    unfold affineNormal
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (D i l)).const_add (covector f i l)
  have hW := (hN i l).mul (hN j m) |>.sub ((hN i m).mul (hN j l))
  have hW' : HasDerivAt (fun t:ℝ=>wedgeEntry (affineNormal f D i t) (affineNormal f D j t) l m)
      (wedgeJet f D i j l m) 0 := by
    convert hW using 1
    · rfl
    · simp [wedgeJet,wedgeEntry,affineNormal]
      ring
  convert (geometricScale_first_jet f hf k dX).mul hW' using 1
  simp [geometricScale_zero f hf,affineNormal,wedgeEntry]

/-- End-to-end local scale reconstruction from the physical
 off-diagonal wedge closure, including *all* ten components:
 the first jet of the original determinant-weighted geometric
 bivector equals the differentiated physical bivector. -/
theorem native_conormal_geometric_first_jet (f : Flag) (hf : f∈nativeFlags)
    (k : ℝ) (hk : k≠0) (dN : Fin 5→Vec) (dS : Fin 5→Fin 5→ℝ)
    (sym : ∀ i j,dS i j=dS j i)
    (closed : ∀ i,wedgeVanishing (covector f i) (fun l=>weighted f (dS i) l+k*(∑ j,dN j l))) :
    ∃ dX D : Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) ∧
      ∀ i j, i≠j→∀ l m,
      HasDerivAt (fun t:ℝ=>geometricScale f k dX t*
        wedgeEntry (affineNormal f D i t) (affineNormal f D j t) l m)
        (dS i j*wedgeEntry (covector f i) (covector f j) l m+k*wedgeJet f dN i j l m) 0 := by
  obtain ⟨dk,dw,dX,h0,hX,hS,hi⟩:=native_conormal_vertex_tangent f hf k hk dN dS sym closed
  obtain ⟨dX',D',hI,hW⟩:=actual_dilation_adjusts_coefficient f hf k dk hk dX (correctedNormal f dN dw) hi
  refine ⟨dX',D',hI,?_⟩
  intro i j hij l m
  have hJet:=actual_geometric_wedge_first_jet f hf k dX' D' i j l m
  rw [hW i j l m,corrected_wedgeJet] at hJet
  rw [hS i j hij]
  convert hJet using 1 <;> ring

#print axioms native_conormal_geometric_first_jet
#print axioms native_inverse_pair
#print axioms geometricScale_first_jet
#print axioms actual_dilation_adjusts_coefficient
end
end LQG.Continuum.EPRLNativeConormalRigidity
