import LQG.Continuum.EPRLNativeStarParity
import Mathlib.LinearAlgebra.Matrix.Symmetric
import LQG.Continuum.EPRLNativeConormalRigidity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

namespace LQG.Continuum.EPRLNativeStarParity
noncomputable section
set_option maxHeartbeats 600000
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential (M castPoint edgePerturb orientation nOne nTwo)
open scoped BigOperators Matrix

def baryVec (f:Flag) (i:Fin 5) : RV := castPoint (baryI f.order i.val)
def metricFromRods (f:Flag) (L:Fin 5→Fin 5→ℝ) : M :=
  ∑ i:Fin 5,∑ j:Fin 5,(L i j/2) • edgePerturb (baryVec f i) (baryVec f j)

theorem edgePerturb_reflect (u v:RV) :
    edgePerturb (-u) (-v)=edgePerturb u v := by
  ext i j
  simp [edgePerturb]

theorem actual_metric_reflection (r:Row) (hr:r∈triangleTypes)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (L:Fin 5→Fin 5→ℝ) :
    metricFromRods (reflectFlag r f) (fun i j=>L i.rev j.rev)=metricFromRods f L := by
  have h (i:Fin 5) : baryVec (reflectFlag r f) i= -baryVec f i.rev := by
    unfold baryVec
    rw [(actual_reflected_vertex r hr f hf i).1,cast_neg]
  unfold metricFromRods
  simp only [h,edgePerturb_reflect]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  apply Fintype.sum_equiv Fin.revPerm
  intro j
  rfl

theorem metric_from_rods_symmetric (f:Flag) (L:Fin 5→Fin 5→ℝ) :
    (metricFromRods f L).IsSymm := by
  change (metricFromRods f L).transpose=metricFromRods f L
  ext i j
  simp only [metricFromRods,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  simp [edgePerturb,mul_comm,add_comm]

def bilin (G:M) (u v:RV) : ℝ := u ⬝ᵥ (G *ᵥ v)

theorem bilin_swap (G:M) (h:G.IsSymm) (u v:RV) :
    bilin G u v=bilin G v u := h.dotProduct_mulVec_comm
theorem bilin_neg_neg (G:M) (u v:RV) :
    bilin G (-u) (-v)=bilin G u v := by simp [bilin,Matrix.mulVec_neg,neg_dotProduct_neg]
theorem bilin_sub_l (G:M) (u v w:RV) :
    bilin G (u-v) w=bilin G u w-bilin G v w := by simp [bilin,sub_dotProduct]
theorem bilin_sub_r (G:M) (u v w:RV) :
    bilin G u (v-w)=bilin G u v-bilin G u w := by simp [bilin,Matrix.mulVec_sub,dotProduct_sub]

theorem cast_sub (p q:Point) : castPoint (psub p q)=castPoint p-castPoint q := by
  funext k
  fin_cases k <;> simp [castPoint,psub]

theorem actual_reflected_hinge_vectors (r:Row) (hr:r∈triangleTypes) :
    castPoint (pointChartI (maskPoint (opposite r).1))=
      castPoint (pointChartI (maskPoint (r.1+r.2)))-castPoint (pointChartI (maskPoint r.1)) := by
  have h:=List.all_eq_true.mp all_native_reversal.2.2 r hr
  unfold reversalCheck at h
  simp only [Bool.and_eq_true] at h
  rw [of_decide_eq_true h.1.2,cast_sub]

def actualHingeArea (G:M) (r:Row) : ℝ :=
  let u:=castPoint (pointChartI (maskPoint r.1))
  let v:=castPoint (pointChartI (maskPoint (r.1+r.2)))
  Real.sqrt (bilin G u u*bilin G v v-(bilin G u v)^2)/2

theorem actual_hinge_area_reflection (r:Row) (hr:r∈triangleTypes) (G:M) (hs:G.IsSymm) :
    actualHingeArea G (opposite r)=actualHingeArea G r := by
  unfold actualHingeArea
  rw [actual_reflected_hinge_vectors r hr]
  simp only [opposite,Nat.add_comm r.2 r.1]
  let u:=castPoint (pointChartI (maskPoint r.1))
  let v:=castPoint (pointChartI (maskPoint (r.1+r.2)))
  change Real.sqrt (bilin G (v-u) (v-u)*bilin G v v-(bilin G (v-u) v)^2)/2=
    Real.sqrt (bilin G u u*bilin G v v-(bilin G u v)^2)/2
  simp only [bilin_sub_l,bilin_sub_r,bilin_swap G hs v u]
  congr 2
  ring


def edgeBetween (f:Flag) (a b:Fin 5) : RV :=
  LQG.Continuum.EPRLNativeConormalRigidity.edgeVector f b-
    LQG.Continuum.EPRLNativeConormalRigidity.edgeVector f a

theorem actual_bary_edge (f:Flag) (hf:f∈nativeFlags) (i a b:Fin 5) :
    baryVec f i ⬝ᵥ edgeBetween f a b=(if i=b then 1 else 0)-(if i=a then 1 else 0) := by
  unfold edgeBetween
  rw [dotProduct_sub]
  change LQG.Continuum.EPRLNativeConormalRigidity.pair
    (LQG.Continuum.EPRLNativeConormalRigidity.covector f i)
    (LQG.Continuum.EPRLNativeConormalRigidity.edgeVector f b)-
    LQG.Continuum.EPRLNativeConormalRigidity.pair
    (LQG.Continuum.EPRLNativeConormalRigidity.covector f i)
    (LQG.Continuum.EPRLNativeConormalRigidity.edgeVector f a)=_
  rw [LQG.Continuum.EPRLNativeConormalRigidity.actual_dual_pair f hf,
      LQG.Continuum.EPRLNativeConormalRigidity.actual_dual_pair f hf]
  ring

theorem edge_perturb_quadratic (n m v:RV) :
    bilin (edgePerturb n m) v v= -(n ⬝ᵥ v)*(m ⬝ᵥ v) := by
  simp [bilin,Matrix.mulVec,dotProduct,edgePerturb,Fin.sum_univ_four]
  ring

/-- The metric used in the actual geometric star parity really
reproduces every assigned physical squared edge, on the actual native
barycentric simplex. This is not an arbitrary parity-symmetric
replacement metric. -/
theorem actual_metric_reconstructs_rods (f:Flag) (hf:f∈nativeFlags)
    (L:Fin 5→Fin 5→ℝ) (sym:∀ i j,L i j=L j i) (diag:∀ i,L i i=0)
    (a b:Fin 5) :
    bilin (metricFromRods f L) (edgeBetween f a b) (edgeBetween f a b)=L a b := by
  unfold bilin metricFromRods
  simp only [Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have e (i j:Fin 5) :
      edgeBetween f a b ⬝ᵥ (edgePerturb (baryVec f i) (baryVec f j) *ᵥ edgeBetween f a b)=
      -((if i=b then (1:ℝ) else 0)-(if i=a then 1 else 0))*
       ((if j=b then (1:ℝ) else 0)-(if j=a then 1 else 0)) := by
    change bilin (edgePerturb (baryVec f i) (baryVec f j)) (edgeBetween f a b) (edgeBetween f a b)=_
    rw [edge_perturb_quadratic,actual_bary_edge f hf,actual_bary_edge f hf]
  simp only [e]
  have hGeneral (z:ℝ) (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S] :
      (z/2)*(-((if P then (1:ℝ) else 0)-(if Q then 1 else 0))*
        ((if R then (1:ℝ) else 0)-(if S then 1 else 0))) =
      -(if P then if R then z/2 else 0 else 0)+
       (if P then if S then z/2 else 0 else 0)+
       (if Q then if R then z/2 else 0 else 0)-
       (if Q then if S then z/2 else 0 else 0) := by
    by_cases hp:P <;> by_cases hq:Q <;> by_cases hr:R <;> by_cases hs:S <;>
      simp [hp,hq,hr,hs] <;> ring
  have hterm (i j:Fin 5) :
    (L i j/2)*(-((if i=b then (1:ℝ) else 0)-(if i=a then 1 else 0))*
      ((if j=b then (1:ℝ) else 0)-(if j=a then 1 else 0))) =
    -(if i=b then if j=b then L i j/2 else 0 else 0)+
      (if i=b then if j=a then L i j/2 else 0 else 0)+
      (if i=a then if j=b then L i j/2 else 0 else 0)-
      (if i=a then if j=a then L i j/2 else 0 else 0) :=
    hGeneral (L i j) (i=b) (i=a) (j=b) (j=a)
  simp only [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  simp [diag,sym b a]

#print axioms actual_metric_reconstructs_rods

def actualAngleCos (G:M) (n m:RV) : ℝ :=
  -bilin G⁻¹ n m/Real.sqrt ((-bilin G⁻¹ n n)*(-bilin G⁻¹ m m))
def actualSignedAngle (r:Row) (f:Flag) (G:M) : ℝ :=
  let n:=castPoint (nOne r.1 r.2 f)
  let m:=castPoint (nTwo r.1 r.2 f)
  let w:=wedgeDataI r.1 r.2 f
  let c:=actualAngleCos G n m
  if 0<w.K then orientation (w.den:ℝ)*Real.arcosh c
  else -orientation (w.den:ℝ)*Real.arcosh (-c)

/-- Actual oriented signed rapidity on the same Lorentzian local
branch, invariant under simultaneous native inversion and the
corresponding swapped transverse normal order. -/
theorem actual_signed_angle_reflection (r:Row) (hr:r∈triangleTypes)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (G:M) (hs:G.IsSymm) :
    actualSignedAngle (opposite r) (reflectFlag r f) G=actualSignedAngle r f G := by
  obtain ⟨hden,hK,_,_,h1,h2⟩:=actual_reflected_wedge r hr f hf
  have hsInv:G⁻¹.IsSymm := by
    change (G⁻¹).transpose=G⁻¹
    rw [Matrix.transpose_nonsing_inv,hs.eq]
  unfold actualSignedAngle
  dsimp only
  rw [hden,hK,h1,h2,cast_neg,cast_neg]
  have hc (n m:RV) : actualAngleCos G (-m) (-n)=actualAngleCos G n m := by
    unfold actualAngleCos
    rw [bilin_neg_neg,bilin_neg_neg,bilin_neg_neg,bilin_swap _ hsInv m n,mul_comm]
  rw [hc]

/-- The actual normalized geometric wedge contribution for the native
length sample, combining physical area and its original signed boost. -/
def geometricWedge (r:Row) (f:Flag) (L:Fin 5→Fin 5→ℝ) : ℝ :=
  let G:=metricFromRods f L
  actualHingeArea G r*actualSignedAngle r f G

theorem actual_geometric_wedge_reflection (r:Row) (hr:r∈triangleTypes)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (L:Fin 5→Fin 5→ℝ) :
    geometricWedge (opposite r) (reflectFlag r f) (fun i j=>L i.rev j.rev)=geometricWedge r f L := by
  dsimp only [geometricWedge]
  rw [actual_metric_reflection r hr f hf L,actual_hinge_area_reflection r hr _
    (metric_from_rods_symmetric f L),actual_signed_angle_reflection r hr f hf _
      (metric_from_rods_symmetric f L)]

def geometricStar (world:RV→RV→ℝ) (x:RV) (h:ℝ) (r:Row) : ℝ :=
    ((faceFlags r.1 r.2).map (fun f=>geometricWedge r f (rodSample world x h r f))).sum

theorem mapped_sum_from_star_perm {A:Type} (l l':List A) (R:A→A) (F G:A→ℝ)
    (h:(l.map R).Perm l') (he:∀ a∈l,F (R a)=G a) :
    (l'.map F).sum=(l.map G).sum := by
  have hp:=h.map F
  rw [←hp.sum_eq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact he a ha

/-- True complete native local star equality at the SAME physical
triangle centroid, for the genuine reflected geodesic samples. -/
theorem actual_geometric_star_parity (world:RV→RV→ℝ) (x:RV) (h:ℝ)
    (r:Row) (hr:r∈triangleTypes) :
    geometricStar world x h (opposite r)=geometricStar world x (-h) r := by
  unfold geometricStar
  apply mapped_sum_from_star_perm (faceFlags r.1 r.2) (faceFlags (opposite r).1 (opposite r).2)
    (reflectFlag r) (fun f=>geometricWedge (opposite r) f (rodSample world x h (opposite r) f))
    (fun f=>geometricWedge r f (rodSample world x (-h) r f)) (actual_star_perm r hr)
  intro f hf
  have hL : rodSample world x h (opposite r) (reflectFlag r f)=
      fun i j=>rodSample world x (-h) r f i.rev j.rev := by
    funext i j
    exact actual_reflected_rod_samples world x h r hr f hf i j
  rw [hL]
  exact actual_geometric_wedge_reflection r hr f hf (rodSample world x (-h) r f)


def totalGeometricDensity (world:RV→RV→ℝ) (x:RV) (h:ℝ) : ℝ :=
  (triangleTypes.map (geometricStar world x h)).sum

theorem actual_native_density_even (world:RV→RV→ℝ) (x:RV) (h:ℝ) :
    totalGeometricDensity world x h=totalGeometricDensity world x (-h) := by
  unfold totalGeometricDensity
  exact mapped_sum_from_star_perm triangleTypes triangleTypes opposite
    (geometricStar world x h) (geometricStar world x (-h))
    all_native_reversal.2.1 (fun r hr=>actual_geometric_star_parity world x h r hr)

/-- Every odd coefficient of the smooth local geometric star density
vanishes, by actual fifty-type parity at the same centroid. For the
old regular analytic chart the iterated derivatives are the genuine
Taylor coefficients times factorial. -/
theorem actual_native_odd_derivatives_zero (world:RV→RV→ℝ) (x:RV)
    (n:ℕ) (hn:Odd n) :
    iteratedDeriv n (totalGeometricDensity world x) 0=0 := by
  have hEq : (fun h=>totalGeometricDensity world x (-h))=totalGeometricDensity world x :=
    funext (fun h=>(actual_native_density_even world x h).symm)
  have he:=iteratedDeriv_comp_neg n (totalGeometricDensity world x) (0:ℝ)
  rw [hEq,neg_zero,hn.neg_one_pow,neg_smul,one_smul] at he
  linarith

#print axioms actual_native_odd_derivatives_zero

#print axioms actual_metric_reflection
#print axioms actual_signed_angle_reflection
#print axioms actual_geometric_star_parity
end
end LQG.Continuum.EPRLNativeStarParity
