import LQG.Continuum.EPRLNativeRodMotionJet

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 500000

def metricInner (u v:Vec):ℝ :=
  ∑ i:Fin 4,(![-1/4,256/81,256/81,256/81] : Fin 4→ℝ) i*u i*v i

theorem metricInner_symm (u v:Vec):metricInner u v=metricInner v u := by
  simp [metricInner,Fin.sum_univ_four];ring

theorem metricInner_sub_left (u v w:Vec):metricInner (u-v) w=metricInner u w-metricInner v w := by
  simp [metricInner,Fin.sum_univ_four];ring

theorem metricInner_sub_right (u v w:Vec):metricInner u (v-w)=metricInner u v-metricInner u w := by
  simp [metricInner,Fin.sum_univ_four];ring

theorem rodNormSq_inner (u:Vec):rodNormSq u=metricInner u u := rfl

/-- Actual mixed Hodge pairing, not merely the single-face area
normalization; this controls every shared tetra angle at first order. -/
theorem complementary_mixed_gram (u v p q:Vec):
    bivGram (dualWedge u v) (dualWedge p q)=
      (46656:ℝ)^2*(metricInner u p*metricInner v q-metricInner u q*metricInner v p)/4 := by
  simp [bivGram,dualWedge,wedge2,metricInner,covWeight,Fin.sum_univ_four]
  ring

/-- Three independent oriented face forms, with the fourth their
sum. The fourth may have the opposite outward sign; the pair minors
and determinant inverse below are unchanged by any face signs. -/
def tetraU (u v w:Vec) (i:Fin 4):Vec := ![v,w,u,v-u] i
def tetraV (u v w:Vec) (i:Fin 4):Vec := ![w,u,v,w-u] i
def tetraWedge (u v w:Vec) (i:Fin 4):Lin4 := dualWedge (tetraU u v w i) (tetraV u v w i)

def metricDet (x y z p q r:ℝ):ℝ :=
  x*(y*z-r^2)-p*(p*z-q*r)+q*(p*r-q*y)

def cofactorG (x y z p q r:ℝ):Matrix (Fin 3) (Fin 3) ℝ :=
  !![y*z-r^2,q*r-p*z,p*r-q*y;
    q*r-p*z,x*z-q^2,p*q-x*r;
    p*r-q*y,p*q-x*r,x*y-p^2]

def faceBasis (i:Fin 4):Fin 3→ℝ := ![![1,0,0],![0,1,0],![0,0,1],![1,1,1]] i

def areaGram (x y z p q r:ℝ) (i j:Fin 4):ℝ :=
  ((faceBasis i) ⬝ᵥ (cofactorG x y z p q r *ᵥ faceBasis j))/4

/-- Literal metric face Gram of the four tetrahedral triangles.
The orientation of the fourth face is immaterial in the inverse. -/
theorem physical_tetra_gram (u v w:Vec) (i j:Fin 4):
    bivGram (tetraWedge u v w i) (tetraWedge u v w j)=
      (46656:ℝ)^2*areaGram (metricInner u u) (metricInner v v) (metricInner w w)
        (metricInner u v) (metricInner u w) (metricInner v w) i j := by
  unfold tetraWedge
  rw [complementary_mixed_gram]
  fin_cases i <;> fin_cases j <;>
    simp [tetraU,tetraV,areaGram,faceBasis,cofactorG,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three,metricInner_sub_left,metricInner_sub_right] <;>
    (try simp only [metricInner_symm v u,metricInner_symm w u,metricInner_symm w v]) <;> ring

def signedAreaGram (x y z p q r:ℝ) (sign:Fin 4→ℝ) (i j:Fin 4):ℝ :=
  sign i*sign j*areaGram x y z p q r i j

def measuredDet (G:Fin 4→Fin 4→ℝ):ℝ :=
  G 0 0*(G 1 1*G 2 2-G 1 2^2)-
    G 0 1*(G 0 1*G 2 2-G 0 2*G 1 2)+G 0 2*(G 0 1*G 1 2-G 1 1*G 0 2)

def pairMinor (G:Fin 4→Fin 4→ℝ) (i j:Fin 4):ℝ := G i i*G j j-G i j^2

def sharedRodFaces (k:Fin 6):Fin 4×Fin 4 := ![(1,2),(2,0),(0,1),(0,3),(1,3),(2,3)] k
def trueRodSquared (x y z p q r:ℝ) (k:Fin 6):ℝ := ![x,y,z,z+y-2*r,z+x-2*q,y+x-2*p] k

/-- The existing three-face reconstruction cofactor identity extends
verbatim to the induced metric in four physical dimensions. -/
theorem area_gram_det (x y z p q r:ℝ):
    measuredDet (areaGram x y z p q r)=(metricDet x y z p q r)^2/64 := by
  simp [measuredDet,areaGram,faceBasis,cofactorG,metricDet,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem area_gram_minor (x y z p q r:ℝ) (k:Fin 6):
    pairMinor (areaGram x y z p q r) (sharedRodFaces k).1 (sharedRodFaces k).2=
      metricDet x y z p q r*trueRodSquared x y z p q r k/16 := by
  fin_cases k <;> simp [pairMinor,sharedRodFaces,trueRodSquared,areaGram,
    faceBasis,cofactorG,metricDet,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem signed_det (x y z p q r:ℝ) (s:Fin 4→ℝ) (hs:∀ i,s i^2=1):
    measuredDet (signedAreaGram x y z p q r s)=measuredDet (areaGram x y z p q r) := by
  calc
    _ = (s 0)^2*(s 1)^2*(s 2)^2*measuredDet (areaGram x y z p q r) := by
      unfold measuredDet signedAreaGram;ring
    _ = _ := by simp [hs]

theorem signed_minor (x y z p q r:ℝ) (s:Fin 4→ℝ) (hs:∀ i,s i^2=1) (i j:Fin 4):
    pairMinor (signedAreaGram x y z p q r s) i j=pairMinor (areaGram x y z p q r) i j := by
  calc
    _ = (s i)^2*(s j)^2*pairMinor (areaGram x y z p q r) i j := by
      unfold pairMinor signedAreaGram;ring
    _ = _ := by simp [hs]

def inverseRod (G:Fin 4→Fin 4→ℝ) (k:Fin 6):ℝ :=
  2*pairMinor G (sharedRodFaces k).1 (sharedRodFaces k).2/Real.sqrt (measuredDet G)

/-- All six actual edge lengths are recovered without a relative
outward-face orientation assumption. This is the exact same Gram
inverse used by the original tetrahedron shape reconstruction. -/
theorem signed_area_inverse (x y z p q r:ℝ) (s:Fin 4→ℝ) (hs:∀ i,s i^2=1)
    (hp:0<metricDet x y z p q r) (k:Fin 6):
    inverseRod (signedAreaGram x y z p q r s) k=trueRodSquared x y z p q r k := by
  rw [inverseRod,signed_det x y z p q r s hs,signed_minor x y z p q r s hs,
    area_gram_det,area_gram_minor,Real.sqrt_div' _ (by norm_num:0≤(64:ℝ)),
    Real.sqrt_sq hp.le,show Real.sqrt (64:ℝ)=8 by rw [show (64:ℝ)=(8:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  field_simp [hp.ne']
  ring

#print axioms complementary_mixed_gram
#print axioms physical_tetra_gram
#print axioms signed_area_inverse
end
end LQG.Continuum.EPRLNativeFluxGramReadout
