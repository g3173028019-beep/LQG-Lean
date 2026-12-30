import LQG.Continuum.EPRLTetraFiveShapeReadout
import LQG.SpinFoam.RotationCoherence
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LQG.Continuum.EPRLNativeFiveGramChart
noncomputable section
open Matrix Filter
open scoped BigOperators Matrix Topology
set_option maxHeartbeats 600000
abbrev V3:=Fin 3→ℝ
abbrev G5:=Fin 5→ℝ

def d (u v:V3):ℝ:=u⬝ᵥv
def beta (g:G5):ℝ:=Real.sqrt (1-(g 0)^2)
def y2 (g:G5):ℝ:=(g 3-g 0*g 1)/beta g
def y3 (g:G5):ℝ:=(g 4-g 0*g 2)/beta g
def rad2 (g:G5):ℝ:=1-(g 1)^2-(y2 g)^2
def rad3 (g:G5):ℝ:=1-(g 2)^2-(y3 g)^2
def coordChart (s2 s3:ℝ) (g:G5):Fin 4→V3:=
  ![![1,0,0],![g 0,beta g,0],![g 1,y2 g,s2*Real.sqrt (rad2 g)],
    ![g 2,y3 g,s3*Real.sqrt (rad3 g)]]

def fivePair (i:Fin 5):Fin 4×Fin 4:=![(0,1),(0,2),(0,3),(1,2),(1,3)] i
def fiveGram (n:Fin 4→V3):G5:=fun i=>d (n (fivePair i).1) (n (fivePair i).2)

theorem chart_unit (s2 s3:ℝ) (h2:s2^2=1) (h3:s3^2=1) (g:G5)
    (hb:0<1-(g 0)^2) (hr2:0<rad2 g) (hr3:0<rad3 g) (i:Fin 4):
    d (coordChart s2 s3 g i) (coordChart s2 s3 g i)=1 := by
  fin_cases i <;> simp [coordChart,d,vec3_dotProduct]
  · rw [←pow_two,←pow_two,beta,Real.sq_sqrt hb.le];ring
  · simp only [←pow_two,mul_pow,h2,one_mul]
    rw [Real.sq_sqrt hr2.le,rad2]
    ring
  · simp only [←pow_two,mul_pow,h3,one_mul]
    rw [Real.sq_sqrt hr3.le,rad3]
    ring

theorem exact_five_gram (s2 s3:ℝ) (g:G5) (hb:0<1-(g 0)^2):
    fiveGram (coordChart s2 s3 g)=g := by
  funext i
  fin_cases i <;> simp [fiveGram,fivePair,coordChart,d,vec3_dotProduct,y2,y3] <;>
    field_simp [show beta g≠0 from (Real.sqrt_pos.2 hb).ne'] <;> ring

def signOf (x:ℝ):ℝ:=if x<0 then -1 else 1
theorem signOf_sq (x:ℝ):(signOf x)^2=1 := by unfold signOf; split <;> norm_num
theorem signed_sqrt_sq (x:ℝ):signOf x*Real.sqrt (x^2)=x := by
  rw [Real.sqrt_sq_eq_abs,signOf]
  split
  · rw [abs_of_neg (by assumption)];ring
  · rw [abs_of_nonneg (le_of_not_gt ‹¬x<0›)];ring

/-- A common oriented rest frame is chosen once, from original face
zero and face one; the corresponding third axis is their actual
oriented cross product. -/
def e0 (n:Fin 4→V3):V3:=n 0
def e1 (n:Fin 4→V3):V3:=
  fun i=>(n 1 i-(d (n 0) (n 1))*n 0 i)/beta (fiveGram n)
def e2 (n:Fin 4→V3):V3:=e0 n ⨯₃ e1 n
def frame (n:Fin 4→V3):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>![e0 n,e1 n,e2 n] j i

theorem frame_orthonormal (n:Fin 4→V3) (hu:∀ i,d (n i) (n i)=1)
    (hb:0<1-(fiveGram n 0)^2):
    (frame n)ᵀ*frame n=1 := by
  let α:=d (n 0) (n 1)
  let b:=beta (fiveGram n)
  have hα:fiveGram n 0=α:=rfl
  have hB:b^2=1-α^2:=by
    unfold b beta;rw [Real.sq_sqrt hb.le,hα]
  have hbn:b≠0:=(Real.sqrt_pos.2 hb).ne'
  have h0:d (e0 n) (e0 n)=1:=hu 0
  have h1:d (e1 n) (e1 n)=1:=by
    have hN (x:V3):d x x=(x 0)^2+(x 1)^2+(x 2)^2:=by simp [d,vec3_dotProduct];ring
    have hN0:=hu 0;have hN1:=hu 1
    rw [hN] at hN0 hN1
    have hα':α=n 0 0*n 1 0+n 0 1*n 1 1+n 0 2*n 1 2:=by simp [α,d,vec3_dotProduct]
    rw [hN]
    change ((n 1 0-α*n 0 0)/b)^2+((n 1 1-α*n 0 1)/b)^2+((n 1 2-α*n 0 2)/b)^2=1
    field_simp [hbn]
    nlinarith [hB,hN0,hN1,hα',congrArg (fun z=>α*z) hα',
      congrArg (fun z=>α^2*z) hN0]
  have h01:d (e0 n) (e1 n)=0 := by
    have hN0:=hu 0
    unfold d at hN0
    simp [vec3_dotProduct] at hN0
    have hα':α=n 0 0*n 1 0+n 0 1*n 1 1+n 0 2*n 1 2:=by simp [α,d,vec3_dotProduct]
    unfold d e0 e1
    simp only [vec3_dotProduct]
    change n 0 0*((n 1 0-α*n 0 0)/b)+n 0 1*((n 1 1-α*n 0 1)/b)+n 0 2*((n 1 2-α*n 0 2)/b)=0
    field_simp [hbn]
    nlinarith [hα',congrArg (fun z=>α*z) hN0]
  have crossNorm (u v:V3):d (u ⨯₃ v) (u ⨯₃ v)=d u u*d v v-(d u v)^2:=by
    simp [d,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail];ring
  have cross0 (u v:V3):d u (u ⨯₃ v)=0:=by simp [d,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail];ring
  have cross1 (u v:V3):d v (u ⨯₃ v)=0:=by simp [d,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail];ring
  have h2:d (e2 n) (e2 n)=1 := by rw [e2,crossNorm,h0,h1,h01];norm_num
  have h02:d (e0 n) (e2 n)=0:=cross0 _ _
  have h12:d (e1 n) (e2 n)=0:=cross1 _ _
  ext i j
  change d (![e0 n,e1 n,e2 n] i) (![e0 n,e1 n,e2 n] j)=_
  fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,h01,h02,h12,Matrix.one_apply] <;>
    first | exact (dotProduct_comm _ _).trans h01 | exact (dotProduct_comm _ _).trans h02 | exact (dotProduct_comm _ _).trans h12

def toCoord (n:Fin 4→V3) (v:V3):V3:=(frame n)ᵀ*ᵥv
def fromCoord (n:Fin 4→V3) (v:V3):V3:=frame n*ᵥv

theorem from_to_cancel (n:Fin 4→V3) (h:(frame n)ᵀ*frame n=1) (v:V3):
    fromCoord n (toCoord n v)=v := by
  unfold fromCoord toCoord
  rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp h,Matrix.one_mulVec]

theorem toCoord_dot (n:Fin 4→V3) (h:(frame n)ᵀ*frame n=1) (u v:V3):
    d (toCoord n u) (toCoord n v)=d u v := by
  unfold d toCoord
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.vecMul_transpose,Matrix.vecMul_vecMul,
    Matrix.transpose_transpose,mul_eq_one_comm.mp h,Matrix.vecMul_one,dotProduct_comm]

theorem fromCoord_dot (n:Fin 4→V3) (h:(frame n)ᵀ*frame n=1) (u v:V3):
    d (fromCoord n u) (fromCoord n v)=d u v := by
  unfold d fromCoord
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.vecMul_transpose,Matrix.vecMul_vecMul,
    h,Matrix.vecMul_one,dotProduct_comm]

theorem toCoord_component (n:Fin 4→V3) (v:V3) (i:Fin 3):
    toCoord n v i=d (![e0 n,e1 n,e2 n] i) v := rfl

theorem toCoord_first (n:Fin 4→V3) (h:(frame n)ᵀ*frame n=1):
    toCoord n (n 0)=![1,0,0] := by
  have he:n 0=frame n*ᵥPi.single 0 1:=by rw [Matrix.mulVec_single_one];rfl
  rw [he,toCoord,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  funext i;fin_cases i <;> simp [Pi.single_apply]

theorem toCoord_second (n:Fin 4→V3) (h:(frame n)ᵀ*frame n=1)
    (hb:0<1-(fiveGram n 0)^2):
    toCoord n (n 1)=![fiveGram n 0,beta (fiveGram n),0] := by
  have he:n 1=frame n*ᵥ![fiveGram n 0,beta (fiveGram n),0] := by
    funext i
    simp [frame,Matrix.mulVec,dotProduct,Fin.sum_univ_three,e0,e1]
    change n 1 i=n 0 i*d (n 0) (n 1)+
      ((n 1 i-d (n 0) (n 1)*n 0 i)/beta (fiveGram n))*beta (fiveGram n)
    field_simp [show beta (fiveGram n)≠0 from (Real.sqrt_pos.2 hb).ne']
    ring
  rw [he,toCoord,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem toCoord_other_x (n:Fin 4→V3) (v:V3):
    toCoord n v 0=d (n 0) v:=rfl

theorem toCoord_other_y (n:Fin 4→V3) (v:V3) :
    toCoord n v 1=(d (n 1) v-fiveGram n 0*d (n 0) v)/beta (fiveGram n) := by
  simp [toCoord_component,e1,d,vec3_dotProduct,fiveGram,fivePair]
  ring

/-- Actual original reference coordinates and two nonzero signed
transverse components determine the local orientation choices. -/
theorem chart_reference (n:Fin 4→V3) (hu:∀ i,d (n i) (n i)=1)
    (hb:0<1-(fiveGram n 0)^2):
    coordChart (signOf (toCoord n (n 2) 2)) (signOf (toCoord n (n 3) 2)) (fiveGram n)=
      fun i=>toCoord n (n i) := by
  have hO:=frame_orthonormal n hu hb
  have hX2:toCoord n (n 2) 0=fiveGram n 1 := rfl
  have hX3:toCoord n (n 3) 0=fiveGram n 2 := rfl
  have hY2:toCoord n (n 2) 1=y2 (fiveGram n) := toCoord_other_y n _
  have hY3:toCoord n (n 3) 1=y3 (fiveGram n) := toCoord_other_y n _
  have hN2:d (toCoord n (n 2)) (toCoord n (n 2))=1:= (toCoord_dot n hO _ _).trans (hu 2)
  have hN3:d (toCoord n (n 3)) (toCoord n (n 3))=1:= (toCoord_dot n hO _ _).trans (hu 3)
  have hR2:rad2 (fiveGram n)=(toCoord n (n 2) 2)^2:=by
    simp [d,vec3_dotProduct,←pow_two,hX2,hY2] at hN2
    unfold rad2
    linarith
  have hR3:rad3 (fiveGram n)=(toCoord n (n 3) 2)^2:=by
    simp [d,vec3_dotProduct,←pow_two,hX3,hY3] at hN3
    unfold rad3
    linarith
  funext i
  fin_cases i
  · exact (toCoord_first n hO).symm
  · exact (toCoord_second n hO hb).symm
  · funext j;fin_cases j <;> simp [coordChart,hX2,hY2,hR2,signed_sqrt_sq]
  · funext j;fin_cases j <;> simp [coordChart,hX3,hY3,hR3,signed_sqrt_sq]

/-- Actual proper common-frame chart lift. Its given scalar input is
the five free normalized Gram coordinates, EXACTLY, and its output
consists of unit spatial normals in the original common frame. -/
def physicalChart (n:Fin 4→V3) (g:G5):Fin 4→V3 :=
  fun i=>fromCoord n (coordChart (signOf (toCoord n (n 2) 2)) (signOf (toCoord n (n 3) 2)) g i)

theorem physicalChart_base (n:Fin 4→V3) (hu:∀ i,d (n i) (n i)=1)
    (hb:0<1-(fiveGram n 0)^2):
    physicalChart n (fiveGram n)=n := by
  funext i
  unfold physicalChart
  rw [chart_reference n hu hb,from_to_cancel n (frame_orthonormal n hu hb)]

theorem physicalChart_exact (n:Fin 4→V3) (hu:∀ i,d (n i) (n i)=1)
    (hn:0<1-(fiveGram n 0)^2) (g:G5)
    (hb:0<1-(g 0)^2) (h2:0<rad2 g) (h3:0<rad3 g):
    (∀ i,d (physicalChart n g i) (physicalChart n g i)=1) ∧
    fiveGram (physicalChart n g)=g := by
  have hO:=frame_orthonormal n hu hn
  constructor
  · intro i
    unfold physicalChart
    rw [fromCoord_dot n hO]
    exact chart_unit _ _ (signOf_sq _) (signOf_sq _) g hb h2 h3 i
  · unfold fiveGram
    funext i
    unfold physicalChart
    rw [fromCoord_dot n hO]
    exact congrFun (exact_five_gram _ _ g hb) i


theorem beta_smooth (g0:G5) (hb:0<1-(g0 0)^2):ContDiffAt ℝ 2 beta g0 := by
  unfold beta
  have h:ContDiffAt ℝ 2 (fun g:G5=>1-(g 0)^2) g0:=by fun_prop
  exact h.sqrt hb.ne'

theorem y2_smooth (g0:G5) (hb:0<1-(g0 0)^2):ContDiffAt ℝ 2 y2 g0 := by
  unfold y2
  have h:ContDiffAt ℝ 2 (fun g:G5=>g 3-g 0*g 1) g0:=by fun_prop
  exact h.div (beta_smooth g0 hb) (Real.sqrt_pos.2 hb).ne'

theorem y3_smooth (g0:G5) (hb:0<1-(g0 0)^2):ContDiffAt ℝ 2 y3 g0 := by
  unfold y3
  have h:ContDiffAt ℝ 2 (fun g:G5=>g 4-g 0*g 2) g0:=by fun_prop
  exact h.div (beta_smooth g0 hb) (Real.sqrt_pos.2 hb).ne'

theorem rad2_smooth (g0:G5) (hb:0<1-(g0 0)^2):ContDiffAt ℝ 2 rad2 g0 := by
  have h:ContDiffAt ℝ 2 (fun g:G5=>1-(g 1)^2) g0:=by fun_prop
  exact h.sub ((y2_smooth g0 hb).pow 2)

theorem rad3_smooth (g0:G5) (hb:0<1-(g0 0)^2):ContDiffAt ℝ 2 rad3 g0 := by
  have h:ContDiffAt ℝ 2 (fun g:G5=>1-(g 2)^2) g0:=by fun_prop
  exact h.sub ((y3_smooth g0 hb).pow 2)

theorem coordChart_smooth (s2 s3:ℝ) (g0:G5)
    (hb:0<1-(g0 0)^2) (h2:0<rad2 g0) (h3:0<rad3 g0) (i:Fin 4) (k:Fin 3):
    ContDiffAt ℝ 2 (fun g:G5=>coordChart s2 s3 g i k) g0 := by
  fin_cases i <;> fin_cases k <;> simp [coordChart] <;>
    first | exact beta_smooth g0 hb | exact y2_smooth g0 hb | exact y3_smooth g0 hb |
    exact contDiffAt_const.mul ((rad2_smooth g0 hb).sqrt h2.ne') |
    exact contDiffAt_const.mul ((rad3_smooth g0 hb).sqrt h3.ne') | fun_prop

theorem physicalChart_smooth (n:Fin 4→V3) (g0:G5)
    (hb:0<1-(g0 0)^2) (h2:0<rad2 g0) (h3:0<rad3 g0):
    ∀ i,ContDiffAt ℝ 2 (fun g:G5=>physicalChart n g i) g0 := by
  intro i
  apply contDiffAt_pi.mpr
  intro k
  change ContDiffAt ℝ 2 (fun g:G5=>∑ j:Fin 3,frame n k j *
    coordChart (signOf (toCoord n (n 2) 2)) (signOf (toCoord n (n 3) 2)) g i j) g0
  exact ContDiffAt.sum (fun j _=>contDiffAt_const.mul (coordChart_smooth _ _ g0 hb h2 h3 i j))

theorem reference_radicands (n:Fin 4→V3) (hu:∀ i,d (n i) (n i)=1)
    (hb:0<1-(fiveGram n 0)^2):
    rad2 (fiveGram n)=(toCoord n (n 2) 2)^2 ∧
    rad3 (fiveGram n)=(toCoord n (n 3) 2)^2 := by
  have hO:=frame_orthonormal n hu hb
  constructor
  · have hN:= (toCoord_dot n hO (n 2) (n 2)).trans (hu 2)
    have hX:toCoord n (n 2) 0=fiveGram n 1:=rfl
    have hY:toCoord n (n 2) 1=y2 (fiveGram n):=toCoord_other_y n _
    simp [d,vec3_dotProduct,←pow_two,hX,hY] at hN
    unfold rad2;linarith
  · have hN:= (toCoord_dot n hO (n 3) (n 3)).trans (hu 3)
    have hX:toCoord n (n 3) 0=fiveGram n 2:=rfl
    have hY:toCoord n (n 3) 1=y3 (fiveGram n):=toCoord_other_y n _
    simp [d,vec3_dotProduct,←pow_two,hX,hY] at hN
    unfold rad3;linarith

/-- The actual five normalized Gram increments provide a genuine
multivariate C² shape chart in the original common spatial frame.
It is exactly unit and has exactly the prescribed five Gram entries
on a neighborhood, with fixed reference orientation. -/
theorem actual_five_gram_local_chart (n:Fin 4→V3)
    (hu:∀ i,d (n i) (n i)=1) (hb:0<1-(fiveGram n 0)^2)
    (hz2:toCoord n (n 2) 2≠0) (hz3:toCoord n (n 3) 2≠0):
    ∃ N:Fin 4→G5→V3,(∀ i,N i 0=n i) ∧
      (∀ i,ContDiffAt ℝ 2 (N i) 0) ∧
      ∀ᶠ x in 𝓝 (0:G5),(∀ i,d (N i x) (N i x)=1) ∧
        fiveGram (fun i=>N i x)=fiveGram n+x := by
  let g0:=fiveGram n
  obtain ⟨h2,h3⟩:=reference_radicands n hu hb
  have hp2:0<rad2 g0:=by rw [h2];exact sq_pos_of_ne_zero hz2
  have hp3:0<rad3 g0:=by rw [h3];exact sq_pos_of_ne_zero hz3
  let G:G5→G5:=fun x=>g0+x
  have hG:ContDiff ℝ 2 G:=by unfold G;fun_prop
  have hG0:G 0=g0:=by simp [G]
  have hbs:ContinuousAt (fun x:G5=>1-(G x 0)^2) 0:=by unfold G;fun_prop
  have h2s:ContinuousAt (fun x:G5=>rad2 (G x)) 0:=by
    have h:ContinuousAt rad2 (G 0):=by rw [hG0];exact (rad2_smooth g0 hb).continuousAt
    exact h.comp hG.continuous.continuousAt
  have h3s:ContinuousAt (fun x:G5=>rad3 (G x)) 0:=by
    have h:ContinuousAt rad3 (G 0):=by rw [hG0];exact (rad3_smooth g0 hb).continuousAt
    exact h.comp hG.continuous.continuousAt
  refine ⟨fun i x=>physicalChart n (G x) i,?_,?_,?_⟩
  · intro i
    change physicalChart n (G 0) i=n i
    rw [hG0];exact congrFun (physicalChart_base n hu hb) i
  · intro i
    have h:ContDiffAt ℝ 2 (fun g=>physicalChart n g i) (G 0):=by
      rw [hG0];exact physicalChart_smooth n g0 hb hp2 hp3 i
    exact h.comp 0 hG.contDiffAt
  · have hbp:0<(fun x:G5=>1-(G x 0)^2) 0:=by change 0<1-(G 0 0)^2;rw [hG0];exact hb
    have h2p:0<(fun x:G5=>rad2 (G x)) 0:=by change 0<rad2 (G 0);rw [hG0];exact hp2
    have h3p:0<(fun x:G5=>rad3 (G x)) 0:=by change 0<rad3 (G 0);rw [hG0];exact hp3
    filter_upwards [hbs.eventually (lt_mem_nhds hbp),
      h2s.eventually (lt_mem_nhds h2p),h3s.eventually (lt_mem_nhds h3p)] with x hxb hx2 hx3
    exact physicalChart_exact n hu hb (G x) hxb hx2 hx3

#print axioms actual_five_gram_local_chart
#print axioms frame_orthonormal
#print axioms physicalChart_base
#print axioms physicalChart_exact
end
end LQG.Continuum.EPRLNativeFiveGramChart
