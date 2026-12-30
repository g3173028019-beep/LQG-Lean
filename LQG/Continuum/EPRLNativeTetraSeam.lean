import LQG.Continuum.EPRLNativeMixedCofactor

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open Filter Matrix
open scoped BigOperators Matrix Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

def tetVertex (a:Tet) (i:Fin 4):Tet:=a.succAbove i
def oppIndex (i:Fin 4):Fin 4:=![1,2,3,0] i
def tetOpp (a:Tet) (i:Fin 4):Tet:=tetVertex a (oppIndex i)
theorem tetOpp_ne (a:Tet) (i:Fin 4):a≠tetOpp a i:=Fin.ne_succAbove _ _

def tetFace (a:Tet) (i:Fin 4):Face :=
  if h:a<tetOpp a i then ⟨(a,tetOpp a i),h⟩
  else ⟨(tetOpp a i,a),(lt_or_gt_of_ne (tetOpp_ne a i)).resolve_left h⟩

def tetU (f:Flag) (dX:Fin 5→Vec) (a:Tet) (t:ℝ):Vec:=movingPrimal f dX (tetVertex a 0) (tetVertex a 1) t
def tetV (f:Flag) (dX:Fin 5→Vec) (a:Tet) (t:ℝ):Vec:=movingPrimal f dX (tetVertex a 0) (tetVertex a 2) t
def tetW (f:Flag) (dX:Fin 5→Vec) (a:Tet) (t:ℝ):Vec:=movingPrimal f dX (tetVertex a 0) (tetVertex a 3) t

/-- Actual physical sorted local face vertices for the same native
tetrahedron, including the fourth face opposite its base vertex. -/
theorem actual_tet_face_slots (a:Tet) (i:Fin 4):
    (triBase (tetFace a i),triLeg (tetFace a i),triLeg' (tetFace a i)) =
      (![ (tetVertex a 0,tetVertex a 2,tetVertex a 3),
          (tetVertex a 0,tetVertex a 1,tetVertex a 3),
          (tetVertex a 0,tetVertex a 1,tetVertex a 2),
          (tetVertex a 1,tetVertex a 2,tetVertex a 3)] :
          Fin 4→Tet×Tet×Tet) i := by
  have H:∀ a:Tet,∀ i:Fin 4,
    (triBase (tetFace a i),triLeg (tetFace a i),triLeg' (tetFace a i)) =
      (![ (tetVertex a 0,tetVertex a 2,tetVertex a 3),
          (tetVertex a 0,tetVertex a 1,tetVertex a 3),
          (tetVertex a 0,tetVertex a 1,tetVertex a 2),
          (tetVertex a 1,tetVertex a 2,tetVertex a 3)] : Fin 4→Tet×Tet×Tet) i := by decide +kernel
  exact H a i

theorem movingPrimal_sub (f:Flag) (dX:Fin 5→Vec) (a b c:Tet) (t:ℝ):
    movingPrimal f dX b c t=movingPrimal f dX a c t-movingPrimal f dX a b t := by
  funext l; simp [movingPrimal];ring

theorem dualWedge_swap (u v:Vec) (i j:Fin 4):dualWedge u v i j= -dualWedge v u i j := by
  fin_cases i <;> fin_cases j <;> simp [dualWedge,wedge2] <;> ring

def slotOrientation (i:Fin 4):ℝ:= ![1,-1,1,1] i

theorem slotOrientation_sq (i:Fin 4):(slotOrientation i)^2=1:=by fin_cases i <;> norm_num [slotOrientation]

theorem tetra_face_form (f:Flag) (dX:Fin 5→Vec) (a:Tet) (i:Fin 4) (t:ℝ) (l m:Fin 4):
    dualWedge (movingU f dX (tetFace a i) t) (movingV f dX (tetFace a i) t) l m=
      slotOrientation i*tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) i l m := by
  have h:=actual_tet_face_slots a i
  fin_cases i <;> simp [movingU,movingV,tetraWedge,tetraU,tetraV,tetU,tetV,tetW,slotOrientation] at h ⊢
  · rw [h.1,h.2.1,h.2.2]
  · rw [h.1,h.2.1,h.2.2]
    exact dualWedge_swap _ _ _ _
  · rw [h.1,h.2.1,h.2.2]
  · rw [h.1,h.2.1,h.2.2,movingPrimal_sub f dX (tetVertex a 0) (tetVertex a 1) (tetVertex a 2),
      movingPrimal_sub f dX (tetVertex a 0) (tetVertex a 1) (tetVertex a 3)]

/-- One scalar sign per face, independent of physical perturbation,
relates actual sewn normal bivectors to intrinsic physical tetra face
forms at the original metric point and at first order. -/
theorem actual_tetra_form_jet (f:Flag) (hf:f∈nativeFlags) (c:ℝ)
    (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (a:Tet) (i:Fin 4):
    ∃ s:ℝ,s^2=1 ∧ ∀ l m,SameJet
      (fun t=>geomForm (f:=f) c dX D a (tetOpp a i) t l m)
      (fun t=>c*s*tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) i l m) := by
  obtain ⟨s,hs,hS⟩:=actual_rods_wedge_sameJet f hf dX D hInv c (tetFace a i)
  by_cases h:a<tetOpp a i
  · refine ⟨s*slotOrientation i,by rw [mul_pow,hs,slotOrientation_sq,one_mul],?_⟩
    intro l m
    have hP:=hS l m
    have hA:(fun t=>geomForm (f:=f) c dX D (tetFace a i).val.1 (tetFace a i).val.2 t l m)=
      fun t=>geomForm (f:=f) c dX D a (tetOpp a i) t l m := by funext t;simp [tetFace,h]
    have hB:(fun t=>c*s*dualWedge (movingU f dX (tetFace a i) t) (movingV f dX (tetFace a i) t) l m)=
      fun t=>c*(s*slotOrientation i)*tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) i l m := by
        funext t;rw [tetra_face_form];ring
    rw [hA,hB] at hP
    exact hP
  · refine ⟨-s*slotOrientation i,by rw [mul_pow,neg_sq,hs,slotOrientation_sq,one_mul],?_⟩
    intro l m
    have hP:=(hS l m).const_mul (-1)
    have hA:(fun t=> -1*geomForm (f:=f) c dX D (tetFace a i).val.1 (tetFace a i).val.2 t l m)=
      fun t=>geomForm (f:=f) c dX D a (tetOpp a i) t l m := by
        funext t
        simp only [tetFace,dif_neg h]
        rw [geomForm_swap c dX D a (tetOpp a i)]
        ring
    have hB:(fun t=> -1*(c*s*dualWedge (movingU f dX (tetFace a i) t) (movingV f dX (tetFace a i) t) l m))=
      fun t=>c*(-s*slotOrientation i)*tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) i l m := by
        funext t;rw [tetra_face_form];ring
    rw [hA,hB] at hP
    exact hP

def tetMetric (f:Flag) (dX:Fin 5→Vec) (a:Tet) (t:ℝ):Fin 6→ℝ :=
  let u:=tetU f dX a t
  let v:=tetV f dX a t
  let w:=tetW f dX a t
  ![metricInner u u,metricInner v v,metricInner w w,metricInner u v,metricInner u w,metricInner v w]

def tetMixedGram (f:Flag) (dX:Fin 5→Vec) (a:Tet) (s:Fin 4→ℝ) (t:ℝ):Fin 4→Fin 4→ℝ :=
  let g:=tetMetric f dX a t
  signedAreaGram (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) s

theorem bivGram_two_scale (p q:Fin 4→Fin 4→ℝ) (k l:ℝ):
    bivGram (fun i j=>k*p i j) (fun i j=>l*q i j)=k*l*bivGram p q := by
  simp [bivGram,Fin.sum_univ_four];ring

/-- Actual geometric chart's mixed flux Gram is the true induced
metric's cofactor Gram, at the original point and in the first jet. -/
theorem actual_tet_metric_gram_jet (f:Flag) (hf:f∈nativeFlags) (c:ℝ)
    (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0)
    (hc:c^2*(46656:ℝ)^2=1)
    (a:Tet):
    ∃ s:Fin 4→ℝ,(∀ i,s i^2=1) ∧ ∀ i j,
      SameJet (geomGram (f:=f) c dX D a (tetOpp a i) (tetOpp a j))
        (fun t=>tetMixedGram f dX a s t i j) := by
  choose s hs hG using fun i=>actual_tetra_form_jet f hf c dX D hInv a i
  refine ⟨s,hs,?_⟩
  intro i j
  have h:=(bivGram_jet (hG i) (hG j))
  have hE:(fun t=>bivGram
      (fun l m=>c*s i*tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) i l m)
      (fun l m=>c*s j*tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) j l m))=
      fun t=>tetMixedGram f dX a s t i j := by
    funext t
    calc
      _ = (c*s i)*(c*s j)*bivGram
        (tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) i)
        (tetraWedge (tetU f dX a t) (tetV f dX a t) (tetW f dX a t) j) :=
          bivGram_two_scale _ _ _ _
      _ = _ := by
        rw [physical_tetra_gram]
        change _=s i*s j*areaGram
          (metricInner (tetU f dX a t) (tetU f dX a t))
          (metricInner (tetV f dX a t) (tetV f dX a t))
          (metricInner (tetW f dX a t) (tetW f dX a t))
          (metricInner (tetU f dX a t) (tetV f dX a t))
          (metricInner (tetU f dX a t) (tetW f dX a t))
          (metricInner (tetV f dX a t) (tetW f dX a t)) i j
        calc
          _ = (c^2*(46656:ℝ)^2)*(s i*s j*areaGram
            (metricInner (tetU f dX a t) (tetU f dX a t))
            (metricInner (tetV f dX a t) (tetV f dX a t))
            (metricInner (tetW f dX a t) (tetW f dX a t))
            (metricInner (tetU f dX a t) (tetV f dX a t))
            (metricInner (tetU f dX a t) (tetW f dX a t))
            (metricInner (tetV f dX a t) (tetW f dX a t)) i j) := by ring
          _ = _ := by rw [hc,one_mul]
  rw [hE] at h
  exact h

#print axioms actual_tet_face_slots
#print axioms actual_tetra_form_jet
#print axioms actual_tet_metric_gram_jet
end
end LQG.Continuum.EPRLNativeFluxGramReadout
