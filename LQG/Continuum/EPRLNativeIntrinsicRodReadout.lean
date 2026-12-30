import LQG.Continuum.EPRLNativeMixedCofactor
import LQG.Continuum.EPRLTetraComplexGramCompletion

/-! Concrete intrinsic shape coordinate differential from the six
physical squared rods of a spacelike tetrahedron. The cofactor Gram
is the exact original physical one, and its inverse is already proved
in EPRLNativeMixedCofactor. This is the common readout for all native
translated tetrahedra. -/
namespace LQG.Continuum.EPRLNativeIntrinsicRodReadout
noncomputable section
open EPRLNativeFluxGramReadout EPRLTetraShapeReconstruction Matrix Finset
open scoped Matrix BigOperators Topology
set_option maxHeartbeats 500000
abbrev R6 := Fin 6→ℝ
abbrev C6 := Fin 6→ℂ
abbrev Read := Fin 4⊕Fin 5
abbrev Gram := Fin 4→Fin 4→ℝ

def innerSix (r:R6) : R6 := ![r 0,r 1,r 2,(r 0+r 1-r 5)/2,(r 0+r 2-r 4)/2,(r 1+r 2-r 3)/2]
def outwardSign (i:Fin 4):ℝ := ![1,1,1,-1] i
lemma outwardSign_sq (i:Fin 4):outwardSign i^2=1 := by fin_cases i <;> norm_num [outwardSign]
def gramOfRods (r:R6) : Gram :=
  let g:=innerSix r
  signedAreaGram (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) outwardSign

def rodMetricDet (r:R6):ℝ :=
  let g:=innerSix r
  metricDet (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)

theorem gramOfRods_sym (r:R6) (i j:Fin 4):gramOfRods r i j=gramOfRods r j i := by
  fin_cases i <;> fin_cases j <;> simp [gramOfRods,signedAreaGram,areaGram,cofactorG,faceBasis,outwardSign,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem gramOfRods_closed (r:R6) (i:Fin 4):∑j:Fin 4,gramOfRods r i j=0 := by
  fin_cases i <;> simp [gramOfRods,signedAreaGram,areaGram,cofactorG,faceBasis,outwardSign,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_four] <;> ring

theorem actual_gramOfRods_inverse (r:R6) (h:0<rodMetricDet r) (k:Fin 6) : inverseRod (gramOfRods r) k=r k := by
  let g:=innerSix r
  have H:=signed_area_inverse (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) outwardSign outwardSign_sq h k
  change inverseRod (gramOfRods r) k=trueRodSquared (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) k at H
  rw [H]
  fin_cases k <;> simp [trueRodSquared,g,innerSix] <;> ring

theorem actual_gramOfRods_det (r:R6):measuredDet (gramOfRods r)=rodMetricDet r^2/64 := by
  unfold gramOfRods rodMetricDet
  rw [signed_det _ _ _ _ _ _ _ outwardSign_sq,area_gram_det]

def areaRead (r:R6) (i:Fin 4):ℝ:=Real.sqrt (gramOfRods r i i)
def shapeRead (r:R6) (k:Fin 5):ℝ:=
  let i:=(shapePair k).1; let j:=(shapePair k).2
  gramOfRods r i j/Real.sqrt (gramOfRods r i i*gramOfRods r j j)
def readValue (s:Read) (r:R6):ℝ := Sum.elim (areaRead r) (shapeRead r) s

theorem gram_diff (r:R6) (i j:Fin 4):DifferentiableAt ℝ (fun r:R6=>gramOfRods r i j) r := by
  fin_cases i <;> fin_cases j <;> simp [gramOfRods,signedAreaGram,areaGram,cofactorG,faceBasis,outwardSign,Matrix.mulVec,dotProduct,Fin.sum_univ_three,innerSix] <;> fun_prop

theorem rodMetricDet_cont : Continuous rodMetricDet := by
  unfold rodMetricDet metricDet innerSix
  simp <;> fun_prop

theorem read_diff (r:R6) (hp:∀ i,0<gramOfRods r i i) (s:Read):DifferentiableAt ℝ (readValue s) r := by
  cases s with
  | inl i=>exact (gram_diff r i i).sqrt (hp i).ne'
  | inr k=>
    let i:=(shapePair k).1; let j:=(shapePair k).2
    change DifferentiableAt ℝ (fun s:R6=>gramOfRods s i j/Real.sqrt (gramOfRods s i i*gramOfRods s j j)) r
    have hh : DifferentiableAt ℝ (fun s:R6=>Real.sqrt (gramOfRods s i i*gramOfRods s j j)) r :=
      ((gram_diff r i i).mul (gram_diff r j j)).sqrt (mul_pos (hp i) (hp j)).ne'
    simp only [div_eq_mul_inv]
    exact (gram_diff r i j).mul (hh.inv (Real.sqrt_ne_zero'.2 (mul_pos (hp i) (hp j))))

def realReadout (r:R6) : R6→ₗ[ℝ](Read→ℝ) := LinearMap.pi fun s=>(fderiv ℝ (readValue s) r).toLinearMap

def complexReadout (r:R6) (x:C6) : Read→ℂ :=
  fun s=>(realReadout r (fun i=>(x i).re) s:ℂ)+Complex.I*(realReadout r (fun i=>(x i).im) s:ℂ)

theorem real_readout_jet (r p:R6) (hp:∀ i,0<gramOfRods r i i) (s:Read) :
    HasDerivAt (fun t:ℝ=>readValue s (r+t•p)) (realReadout r p s) 0 := by
  have h1:HasDerivAt (fun t:ℝ=>r+t•p) p 0:=by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const p).const_add r
  have h2:HasFDerivAt (readValue s) (fderiv ℝ (readValue s) r) (r+(0:ℝ)•p) := by
    simpa using (read_diff r hp s).hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

/-- Ordinary squared-rod Gram derivative along actual physical
edge variations. -/
def gramJet (r p:R6) (i j:Fin 4):ℝ:=fderiv ℝ (fun r:R6=>gramOfRods r i j) r p

theorem gram_read_jet (r p:R6) (i j:Fin 4) :
    HasDerivAt (fun t:ℝ=>gramOfRods (r+t•p) i j) (gramJet r p i j) 0 := by
  have h1:HasDerivAt (fun t:ℝ=>r+t•p) p 0:=by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const p).const_add r
  have h2:HasFDerivAt (fun r:R6=>gramOfRods r i j) (fderiv ℝ (fun r:R6=>gramOfRods r i j) r) (r+(0:ℝ)•p) := by
    simpa using (gram_diff r i j).hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

theorem gramJet_sym (r p:R6) (i j:Fin 4):gramJet r p i j=gramJet r p j i := by
  rw [←(gram_read_jet r p i j).deriv,←(gram_read_jet r p j i).deriv]
  congr 1
  funext t
  exact gramOfRods_sym _ _ _

theorem gramJet_closed (r p:R6) (i:Fin 4):∑j:Fin 4,gramJet r p i j=0 := by
  have h:=HasDerivAt.fun_sum (u:=univ) (fun j _=>gram_read_jet r p i j)
  rw [show (fun t:ℝ=>∑j:Fin 4,gramOfRods (r+t•p) i j)=fun _:ℝ=>0 from
    funext fun t=>gramOfRods_closed _ _] at h
  simpa using h.deriv.symm

#print axioms actual_gramOfRods_inverse
#print axioms real_readout_jet
#print axioms gramJet_closed
end
end LQG.Continuum.EPRLNativeIntrinsicRodReadout
