import LQG.Continuum.EPRLNativeCriticalFrames
import LQG.SpinFoam.GeometricClosure
import LQG.Continuum.EPRLNativeConormalRigidity

namespace LQG.Continuum.EPRLNativeNodeClosure
noncomputable section
open LQG.SpinFoam
open LQG.SpinFoam.Benchmark (mink)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeCriticalFrames
open scoped BigOperators

def node (f : Flag) (i : Tet) : Point := baryI f.order i.val
def signedWeight (n : Point) : ℝ := timeSign n*normFactor n
def remainder (i j : Nat) : List Nat :=
  (List.range 5).filter (fun k=>k != i && k != j)
def physicalTriGram (f : Flag) (i j : Nat) : Int :=
  let t := remainder i j
  let p := pointChartI f.vs[t[0]!]!
  let u := psub (pointChartI f.vs[t[1]!]!) p
  let v := psub (pointChartI f.vs[t[2]!]!) p
  dotI u (metricI u)*dotI v (metricI v)-(dotI u (metricI v))^2
def normalK (n m : Point) : Int := -dotI (invMetricI n) m

/-- Actual complementary Gram identity on all ten faces of each
physical native simplex. In particular this includes the ten pinned
physical area rows absent from the optical-only stencil. -/
theorem native_pair_gram :
    nativeFlags.all (fun f=>(List.range 5).all fun i=>(List.range 5).all fun j=>
      if i<j then
        let n := baryI f.order i
        let m := baryI f.order j
        let K := normalK n m
        let H := physicalTriGram f i j
        decide (0<H ∧ (normalSquare n*normalSquare m)<K^2 ∧
          1024*(K^2-normalSquare n*normalSquare m)=81*H ∧
          0<(if 0<(invMetricI n).a then (1:Int) else -1)*
             (if 0<(invMetricI m).a then (1:Int) else -1)*K)
      else true)=true := by decide +kernel

theorem native_pair_data (f : Flag) (hf : f∈nativeFlags) (i j : Tet) (hij : i<j) :
    let n := node f i
    let m := node f j
    let K := normalK n m
    let H := physicalTriGram f i.val j.val
    0<H ∧ normalSquare n*normalSquare m<K^2 ∧
      1024*(K^2-normalSquare n*normalSquare m)=81*H ∧
      0<(if 0<(invMetricI n).a then (1:Int) else -1)*
        (if 0<(invMetricI m).a then (1:Int) else -1)*K := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp native_pair_gram f hf) i.val
      (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  simp only [show i.val<j.val from hij,if_pos] at h
  exact of_decide_eq_true h

def pairCos (f : Flag) (i j : Tet) : ℝ := -mink (futureUnit (node f i)) (futureUnit (node f j))
def pairSin (f : Flag) (i j : Tet) : ℝ :=
  timeSign (node f i)*timeSign (node f j)*Real.sqrt (pairCos f i j^2-1)
def pairRatio (f : Flag) (i j : Tet) : ℝ := pairCos f i j+pairSin f i j
def physicalArea (f : Flag) (i j : Tet) : ℝ :=
  Real.sqrt (physicalTriGram f i.val j.val:ℝ)/648

theorem pair_cos_sq (f : Flag) (hf : f∈nativeFlags) (i j : Tet) :
    pairCos f i j^2 =
      (normalK (node f i) (node f j):ℝ)^2/
      ((normalSquare (node f i):ℝ)*(normalSquare (node f j):ℝ)) := by
  let n:=node f i
  let m:=node f j
  have hn : 0<normalSquare n := (flag_conormal_regular f hf i.val i.isLt).1
  have hm : 0<normalSquare m := (flag_conormal_regular f hf j.val j.isLt).1
  have hnR : 0<(normalSquare n:ℝ) := by exact_mod_cast hn
  have hmR : 0<(normalSquare m:ℝ) := by exact_mod_cast hm
  unfold pairCos
  change (-mink (futureUnit n) (futureUnit m))^2=_
  rw [future_pair_cosine n m hn hm,div_pow,mul_pow,mul_pow,time_sign_square,time_sign_square,
    one_mul,one_mul,Real.sq_sqrt (mul_nonneg hnR.le hmR.le)]
  simp [normalK,n,m]

theorem pair_cos_gt_one (f : Flag) (hf : f∈nativeFlags) (i j : Tet) (hij : i<j) :
    1<pairCos f i j := by
  let n:=node f i
  let m:=node f j
  have hn : 0<normalSquare n := (flag_conormal_regular f hf i.val i.isLt).1
  have hm : 0<normalSquare m := (flag_conormal_regular f hf j.val j.isLt).1
  have hnR : 0<(normalSquare n:ℝ) := by exact_mod_cast hn
  have hmR : 0<(normalSquare m:ℝ) := by exact_mod_cast hm
  obtain ⟨_,hgt,_,hsign⟩ := native_pair_data f hf i j hij
  have hgtR : (normalSquare n:ℝ)*(normalSquare m:ℝ)<(normalK n m:ℝ)^2 := by exact_mod_cast hgt
  have hsignR : 0<timeSign n*timeSign m*(normalK n m:ℝ) := by
    have hcast (p : Point) : ((if 0<(invMetricI p).a then (1:Int) else -1):ℝ)=timeSign p := by
      unfold timeSign
      split <;> norm_num
    have hS : 0<(((if 0<(invMetricI n).a then (1:Int) else -1)*
      (if 0<(invMetricI m).a then (1:Int) else -1)*normalK n m):ℝ) := by exact_mod_cast hsign
    push_cast at hS
    simpa only [timeSign] using hS
  have hpos : 0<pairCos f i j := by
    change 0< -mink (futureUnit n) (futureUnit m)
    rw [future_pair_cosine n m hn hm]
    change 0<timeSign n*timeSign m*(normalK n m:ℝ)/_
    exact div_pos hsignR (Real.sqrt_pos.2 (mul_pos hnR hmR))
  have hs := pair_cos_sq f hf i j
  have hs' : 1<pairCos f i j^2 := by
    rw [hs]
    exact (lt_div_iff₀ (mul_pos hnR hmR)).2 (by simpa using hgtR)
  nlinarith

theorem pair_cs (f : Flag) (hf : f∈nativeFlags) (i j : Tet) (hij : i<j) :
    pairCos f i j^2-pairSin f i j^2=1 := by
  have hc := pair_cos_gt_one f hf i j hij
  unfold pairSin
  rw [mul_pow,mul_pow,time_sign_square,time_sign_square,one_mul,one_mul,
    Real.sq_sqrt (by nlinarith : 0≤pairCos f i j^2-1)]
  ring

theorem ratio_components (f : Flag) (hf : f∈nativeFlags) (i j : Tet) (hij : i<j) :
    let q := pairRatio f i j
    0<q ∧ q⁻¹=pairCos f i j-pairSin f i j := by
  have h := pair_cs f hf i j hij
  have hc := pair_cos_gt_one f hf i j hij
  dsimp [pairRatio]
  have hp : 0<pairCos f i j+pairSin f i j := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0≤-(pairCos f i j+pairSin f i j) by linarith)
      (show 0≤pairCos f i j-pairSin f i j by linarith)]
  refine ⟨hp,?_⟩
  apply inv_eq_of_mul_eq_one_right
  nlinarith

/-- The actual geometric area is the two physical signed conormal
weights times the oriented sinh, with the exact primitive scale. -/
theorem physical_area_weight (f : Flag) (hf : f∈nativeFlags) (i j : Tet) (hij : i<j) :
    signedWeight (node f i)*signedWeight (node f j)*pairSin f i j =
      46656*physicalArea f i j := by
  let n:=node f i
  let m:=node f j
  let H:ℝ:=physicalTriGram f i.val j.val
  let A:ℝ:=normalSquare n
  let B:ℝ:=normalSquare m
  let K:ℝ:=normalK n m
  have hn : 0<normalSquare n := (flag_conormal_regular f hf i.val i.isLt).1
  have hm : 0<normalSquare m := (flag_conormal_regular f hf j.val j.isLt).1
  have ha : 0<A := by dsimp [A]; exact_mod_cast hn
  have hb : 0<B := by dsimp [B]; exact_mod_cast hm
  obtain ⟨hH,_,hdet,_⟩ := native_pair_data f hf i j hij
  have hHR : 0<H := by dsimp [H]; exact_mod_cast hH
  have hdetR : 1024*(K^2-A*B)=81*H := by dsimp [K,A,B,H]; exact_mod_cast hdet
  have hc := pair_cos_gt_one f hf i j hij
  have hcsq := pair_cos_sq f hf i j
  change pairCos f i j^2=K^2/(A*B) at hcsq
  have hs1 := time_sign_square n
  have hs2 := time_sign_square m
  change timeSign n*normFactor n*(timeSign m*normFactor m)*
    (timeSign n*timeSign m*Real.sqrt (pairCos f i j^2-1)) = 46656*(Real.sqrt H/648)
  calc
    _ = (timeSign n)^2*(timeSign m)^2*(normFactor n*normFactor m*Real.sqrt (pairCos f i j^2-1)) := by ring
    _ = normFactor n*normFactor m*Real.sqrt (pairCos f i j^2-1) := by rw [hs1,hs2]; ring
    _ = 46656*(Real.sqrt H/648) := by
      have hL : 0<normFactor n*normFactor m*Real.sqrt (pairCos f i j^2-1) :=
        mul_pos (mul_pos (factor_pos hn) (factor_pos hm)) (Real.sqrt_pos.2 (by nlinarith))
      have hR : 0<46656*(Real.sqrt H/648) := by positivity
      have hsq : (normFactor n*normFactor m*Real.sqrt (pairCos f i j^2-1))^2=
            (46656*(Real.sqrt H/648))^2 := by
        rw [mul_pow,mul_pow,factor_sq hn,factor_sq hm,
          Real.sq_sqrt (by nlinarith : 0≤pairCos f i j^2-1),hcsq]
        change 256*A*(256*B)*(K^2/(A*B)-1)=_
        rw [show (46656*(Real.sqrt H/648))^2=5184*H by
          rw [show 46656*(Real.sqrt H/648)=72*Real.sqrt H by ring,mul_pow,Real.sq_sqrt hHR.le]
          norm_num]
        field_simp [ha.ne',hb.ne']
        nlinarith [congrArg (fun x:ℝ=>A*B*x) hdetR]
      nlinarith


def nativeFrame (f : Flag) (hf : f∈nativeFlags) (i : Tet) : Frame :=
  flagFrame f hf i.val i.isLt

theorem signed_gram_eq (f : Flag) (hf : f∈nativeFlags) (i : Tet) :
    signedWeight (node f i) • boostGram (nativeFrame f hf i)=hermitianFour (rawFour (node f i)) := by
  let n := node f i
  have hn : 0<normalSquare n := (flag_conormal_regular f hf i.val i.isLt).1
  have hp := factor_pos hn
  have ht := time_sign_square n
  have hscale : signedWeight n*(timeSign n/normFactor n)=1 := by
    unfold signedWeight
    field_simp [hp.ne']
    nlinarith [ht]
  have hgram : boostGram (nativeFrame f hf i)=hermitianFour (futureUnit n) :=
    flagFrame_gram ..
  rw [hgram]
  change signedWeight n • hermitianFour (futureUnit n)=hermitianFour (rawFour n)
  unfold futureUnit
  have hscaleFour (c t:ℝ) (u:Benchmark.Four) :
      c • hermitianFour (scaleFour t u)=hermitianFour (scaleFour (c*t) u) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hermitianFour,scaleFour,Complex.real_smul] <;> push_cast <;> ring
  rw [hscaleFour,hscale]
  simp [scaleFour]

theorem native_bary_gram (f : Flag) (hf : f∈nativeFlags) :
    (∑ i:Tet,signedWeight (node f i) • boostGram (nativeFrame f hf i))=0 := by
  simp only [signed_gram_eq]
  have h := LQG.Continuum.EPRLNativeConormalRigidity.actual_bary_sum
  have hh : LQG.Continuum.EPRLNativeConormalRigidity.sumBaryI f=pzero :=
    of_decide_eq_true (List.all_eq_true.mp h f hf)
  have ha := congrArg Point.a hh
  have hb := congrArg Point.b hh
  have hc := congrArg Point.c hh
  have hd := congrArg Point.d hh
  simp [LQG.Continuum.EPRLNativeConormalRigidity.sumBaryI,padd,pzero] at ha hb hc hd
  have haC : (∑ i:Tet,((node f i).a:ℂ))=0 := by
    simp [node,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using ha)
  have hbC : (∑ i:Tet,((node f i).b:ℂ))=0 := by
    simp [node,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hb)
  have hcC : (∑ i:Tet,((node f i).c:ℂ))=0 := by
    simp [node,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hc)
  have hdC : (∑ i:Tet,((node f i).d:ℂ))=0 := by
    simp [node,Fin.sum_univ_succ]
    exact_mod_cast (show _ from by simpa only [add_assoc] using hd)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.sum_apply,hermitianFour,rawFour,invMetricI] <;>
    push_cast <;> simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      haC,hbC,hcC,hdC,mul_zero,add_zero,sub_zero,neg_zero,zero_div] <;>
    simp only [neg_div,←Finset.sum_div,Finset.sum_neg_distrib,←Finset.mul_sum,haC,mul_zero,neg_zero,zero_div]

theorem native_face_original_rest (f : Flag) (hf : f∈nativeFlags)
    (i j : Tet) (hij : i<j) :
    ∃ z xi eta : Spinor,
      z≠(0,0) ∧ sizeSq xi=1 ∧ sizeSq eta=1 ∧
      lorentzRatio (nativeFrame f hf i) (nativeFrame f hf j) z xi eta=1 ∧
      (∀ v,tangentGap (nativeFrame f hf i) (nativeFrame f hf j) z v=0) ∧
      (∀ k,restAxis (nativeFrame f hf i) k (boostGram (nativeFrame f hf j))=
              pairSin f i j*boundaryAxis k xi ∧
           restAxis (nativeFrame f hf j) k (boostGram (nativeFrame f hf i))=
              pairSin f i j*boundaryAxis k eta) := by
  let X:=nativeFrame f hf i
  let Y:=nativeFrame f hf j
  let q:=pairRatio f i j
  obtain ⟨hq,hqinv⟩ := ratio_components f hf i j hij
  change q⁻¹=pairCos f i j-pairSin f i j at hqinv
  have ht : (boostGram (X⁻¹*Y)).trace=(q:ℂ)+(q:ℂ)⁻¹ := by
    rw [relative_trace_from_normals]
    change ( (boostGram X).adjugate*boostGram Y ).trace=_
    rw [show boostGram X=hermitianFour (futureUnit (node f i)) from flagFrame_gram ..,
        show boostGram Y=hermitianFour (futureUnit (node f j)) from flagFrame_gram ..,
        normal_trace_pair]
    rw [show -2*mink (futureUnit (node f i)) (futureUnit (node f j))=2*pairCos f i j by unfold pairCos; ring]
    rw [←Complex.ofReal_inv,hqinv]
    dsimp [q,pairRatio]
    push_cast
    ring
  obtain ⟨z,xi,eta,hz,hxi,heta,hsat,hratio,hcrit,_,_⟩ := geometric_face_exists X Y q hq ht
  refine ⟨z,xi,eta,hz,hxi,heta,hsat,hcrit,?_⟩
  intro k
  have hC : boostC q=(pairCos f i j:ℂ) := by
    unfold boostC
    rw [←Complex.ofReal_inv,hqinv]
    dsimp [q,pairRatio]
    push_cast
    ring
  have hS : boostS q=(pairSin f i j:ℂ) := by
    unfold boostS
    rw [←Complex.ofReal_inv,hqinv]
    dsimp [q,pairRatio]
    push_cast
    ring
  exact rest_face_components X Y hz hxi heta hsat hcrit q hratio _ _ hC hS k

set_option maxHeartbeats 1000000 in
/-- For all five genuine tetrahedral nodes simultaneously the actual
geometric coherent rays solve the original area-weighted closure.
Their spin areas and frames are the native physical geometry. -/
theorem actual_native_node_closure (f : Flag) (hf : f∈nativeFlags) :
    ∃ z xi eta : Face→Spinor,
      (∀ e,z e≠(0,0) ∧ sizeSq (xi e)=1 ∧ sizeSq (eta e)=1 ∧
        lorentzRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2)
          (z e) (xi e) (eta e)=1 ∧
        ∀ v,tangentGap (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (z e) v=0) ∧
      ∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (xi e)
        else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (eta e) else 0)=0 := by
  choose z xi eta hz hx he hsat hcrit hrest using fun e:Face=>native_face_original_rest f hf e.val.1 e.val.2 e.property
  refine ⟨z,xi,eta,fun e=>⟨hz e,hx e,he e,hsat e,hcrit e⟩,?_⟩
  intro a k
  let W (b:Tet):ℝ := signedWeight (node f b)
  let R (b:Tet):ℝ := restAxis (nativeFrame f hf a) k (boostGram (nativeFrame f hf b))
  have hself : W a*R a=0 := by simp [R,rest_self]
  have hsum := congrArg (restAxis (nativeFrame f hf a) k) (native_bary_gram f hf)
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hsum
  change (∑ b:Tet,W b*R b)=0 at hsum
  have hterm (e:Face) :
      (if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (xi e)
        else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (eta e) else 0) =
        W a/46656*(if e.val.1=a then W e.val.2*R e.val.2
          else if e.val.2=a then W e.val.1*R e.val.1 else 0) := by
    have ha := physical_area_weight f hf e.val.1 e.val.2 e.property
    have harea : physicalArea f e.val.1 e.val.2 =
        W e.val.1*W e.val.2*pairSin f e.val.1 e.val.2/46656 := by
      dsimp [W]
      linarith
    by_cases h1:e.val.1=a
    · rw [if_pos h1,if_pos h1,harea]
      have hR : R e.val.2=pairSin f e.val.1 e.val.2*boundaryAxis k (xi e) := by
        dsimp [R]
        rw [←h1]
        exact (hrest e k).1
      rw [hR,←h1]
      ring
    · by_cases h2:e.val.2=a
      · rw [if_neg h1,if_pos h2,if_neg h1,if_pos h2,harea]
        have hR : R e.val.1=pairSin f e.val.1 e.val.2*boundaryAxis k (eta e) := by
          dsimp [R]
          rw [←h2]
          exact (hrest e k).2
        rw [hR,←h2]
        ring
      · simp [h1,h2]
  simp only [hterm,←Finset.mul_sum]
  rw [nodeSumNeighbors a (fun b=>W b*R b) hself,hsum,mul_zero]

#print axioms actual_native_node_closure
#print axioms native_bary_gram

#print axioms native_pair_gram
#print axioms pair_cos_gt_one
#print axioms physical_area_weight
end
end LQG.Continuum.EPRLNativeNodeClosure
