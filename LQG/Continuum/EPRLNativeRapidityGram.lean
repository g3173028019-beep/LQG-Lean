import LQG.Continuum.EPRLNativeNodeClosure
import LQG.SpinFoam.GeometricHessian
import LQG.SpinFoam.GenuineStationaryAction

namespace LQG.Continuum.EPRLNativeVertexHessian
noncomputable section
set_option maxHeartbeats 500000
open LQG.SpinFoam LQG.SpinFoam.GroupHessian Complex Finset Matrix Laplace
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeNodeClosure
open scoped BigOperators Topology
open Filter

def tripleNumerator (n m p : Point) : Int :=
  normalSquare n*normalSquare m*normalSquare p+2*normalK n m*normalK n p*normalK m p-
  (normalK n m)^2*normalSquare p-(normalK n p)^2*normalSquare m-
  (normalK m p)^2*normalSquare n

theorem all_native_triples :
    nativeFlags.all (fun f=>(List.range 4).all fun j=>(List.range 4).all fun k=>
      if j<k then decide (0<tripleNumerator (baryI f.order 0)
        (baryI f.order (j+1)) (baryI f.order (k+1))) else true)=true := by
  decide +kernel

theorem triple_cos_product (f : Flag) (hf : f∈nativeFlags) (i j k : Tet) :
    pairCos f i j*pairCos f i k*pairCos f j k=
      (normalK (EPRLNativeNodeClosure.node f i) (EPRLNativeNodeClosure.node f j):ℝ)*(normalK (EPRLNativeNodeClosure.node f i) (EPRLNativeNodeClosure.node f k):ℝ)*
        (normalK (EPRLNativeNodeClosure.node f j) (EPRLNativeNodeClosure.node f k):ℝ)/
      ((normalSquare (EPRLNativeNodeClosure.node f i):ℝ)*(normalSquare (EPRLNativeNodeClosure.node f j):ℝ)*(normalSquare (EPRLNativeNodeClosure.node f k):ℝ)) := by
  let n:=EPRLNativeNodeClosure.node f i
  let m:=EPRLNativeNodeClosure.node f j
  let p:=EPRLNativeNodeClosure.node f k
  let A:ℝ:=normalSquare n
  let B:ℝ:=normalSquare m
  let C:ℝ:=normalSquare p
  let K:ℝ:=normalK n m
  let L:ℝ:=normalK n p
  let M:ℝ:=normalK m p
  have hn : 0<normalSquare n := (flag_conormal_regular f hf i.val i.isLt).1
  have hm : 0<normalSquare m := (flag_conormal_regular f hf j.val j.isLt).1
  have hp : 0<normalSquare p := (flag_conormal_regular f hf k.val k.isLt).1
  have a : 0<A := by dsimp [A]; exact_mod_cast hn
  have b : 0<B := by dsimp [B]; exact_mod_cast hm
  have c : 0<C := by dsimp [C]; exact_mod_cast hp
  have hs : Real.sqrt (A*B)*Real.sqrt (A*C)*Real.sqrt (B*C)=A*B*C := by
    have hs1 := Real.sq_sqrt (mul_nonneg a.le b.le)
    have hs2 := Real.sq_sqrt (mul_nonneg a.le c.le)
    have hs3 := Real.sq_sqrt (mul_nonneg b.le c.le)
    have h1 : (Real.sqrt (A*B)*Real.sqrt (A*C)*Real.sqrt (B*C))^2 = (A*B*C)^2 := by
      rw [mul_pow,mul_pow,hs1,hs2,hs3]
      ring
    have h2 : 0<Real.sqrt (A*B)*Real.sqrt (A*C)*Real.sqrt (B*C) := by positivity
    have h3 : 0<A*B*C := by positivity
    nlinarith
  unfold pairCos
  change (-Benchmark.mink (futureUnit n) (futureUnit m))*
    (-Benchmark.mink (futureUnit n) (futureUnit p))*
    (-Benchmark.mink (futureUnit m) (futureUnit p))=_
  rw [future_pair_cosine n m hn hm,future_pair_cosine n p hn hp,future_pair_cosine m p hm hp]
  change (timeSign n*timeSign m*K/Real.sqrt (A*B))*
    (timeSign n*timeSign p*L/Real.sqrt (A*C))*
    (timeSign m*timeSign p*M/Real.sqrt (B*C))=K*L*M/(A*B*C)
  calc
    _ = (timeSign n)^2*(timeSign m)^2*(timeSign p)^2*(K*L*M)/
          (Real.sqrt (A*B)*Real.sqrt (A*C)*Real.sqrt (B*C)) := by ring
    _ = K*L*M/(A*B*C) := by rw [time_sign_square,time_sign_square,time_sign_square,hs];ring

theorem native_triangle_gram (f : Flag) (hf : f∈nativeFlags) (j k : Fin 4) (hjk : j<k) :
    0<triangleGram (pairCos f 0 j.succ) (pairCos f 0 k.succ) (pairCos f j.succ k.succ) := by
  let n:=EPRLNativeNodeClosure.node f 0
  let m:=EPRLNativeNodeClosure.node f j.succ
  let p:=EPRLNativeNodeClosure.node f k.succ
  let A:ℝ:=normalSquare n
  let B:ℝ:=normalSquare m
  let C:ℝ:=normalSquare p
  let K:ℝ:=normalK n m
  let L:ℝ:=normalK n p
  let M:ℝ:=normalK m p
  have hn : 0<normalSquare n := (flag_conormal_regular f hf 0 (by decide)).1
  have hm : 0<normalSquare m := (flag_conormal_regular f hf j.succ.val j.succ.isLt).1
  have hp : 0<normalSquare p := (flag_conormal_regular f hf k.succ.val k.succ.isLt).1
  have a : 0<A := by dsimp [A]; exact_mod_cast hn
  have b : 0<B := by dsimp [B]; exact_mod_cast hm
  have c : 0<C := by dsimp [C]; exact_mod_cast hp
  have ht := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all_native_triples f hf) j.val
      (List.mem_range.mpr j.isLt)) k.val (List.mem_range.mpr k.isLt)
  simp only [show j.val<k.val from hjk,if_pos] at ht
  have ht' := of_decide_eq_true ht
  have hnum : 0<A*B*C+2*K*L*M-K^2*C-L^2*B-M^2*A := by
    dsimp [A,B,C,K,L,M,n,m,p,EPRLNativeNodeClosure.node]
    exact_mod_cast ht'
  unfold triangleGram
  rw [show 2*pairCos f 0 j.succ*pairCos f 0 k.succ*pairCos f j.succ k.succ=
      2*(pairCos f 0 j.succ*pairCos f 0 k.succ*pairCos f j.succ k.succ) by ring,
    triple_cos_product f hf,pair_cos_sq f hf,pair_cos_sq f hf,pair_cos_sq f hf]
  change 0<1+2*(K*L*M/(A*B*C))-K^2/(A*B)-L^2/(A*C)-M^2/(B*C)
  rw [show 1+2*(K*L*M/(A*B*C))-K^2/(A*B)-L^2/(A*C)-M^2/(B*C)=
      (A*B*C+2*K*L*M-K^2*C-L^2*B-M^2*A)/(A*B*C) by
        field_simp [a.ne',b.ne',c.ne'] <;> ring]
  positivity

theorem actual_frame_cosh (f : Flag) (hf : f∈nativeFlags) (i j : Tet) :
    coshBetween (nativeFrame f hf i) (nativeFrame f hf j)=pairCos f i j := by
  unfold coshBetween
  rw [relative_trace_from_normals,
    show boostGram (nativeFrame f hf i)=hermitianFour (futureUnit (EPRLNativeNodeClosure.node f i)) from flagFrame_gram ..,
    show boostGram (nativeFrame f hf j)=hermitianFour (futureUnit (EPRLNativeNodeClosure.node f j)) from flagFrame_gram ..,
    normal_trace_pair,Complex.ofReal_re]
  unfold pairCos
  ring


#print axioms all_native_triples
#print axioms native_triangle_gram
#print axioms actual_frame_cosh
end
end LQG.Continuum.EPRLNativeVertexHessian
