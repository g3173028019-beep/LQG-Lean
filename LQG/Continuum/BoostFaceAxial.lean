import LQG.Continuum.BoostTraceJets
import LQG.Continuum.BoostStrandPath
/-! Han §V Eq. (14), commuting Cartan geometry: an arbitrary axial small
rotation and arbitrary signed axial corner rapidities, in particular the
physical four corners. Compute the actual traced product of compressed
Lorentzian magnetic integrals, not the trace of an assumed Gaussian. -/
noncomputable section
open Finset Complex
open scoped BigOperators
namespace LQG.Continuum.BoostJet
def byWeight (n k:ℕ) (g theta:ℝ) (xs:List ℝ):Path:=
  if h:0<n ∧ k≤n then strandPath h.1 h.2 g theta xs else Path.phase 0
def face (n:ℕ) (g theta:ℝ) (xs:List ℝ):Path where
  val r:=avg n (fun k=>(byWeight n k g theta xs).val r)
  v r:=avg n (fun k=>(byWeight n k g theta xs).v r)
  a r:=avg n (fun k=>(byWeight n k g theta xs).a r)
  d r:=(HasDerivAt.fun_sum (fun k (_:k∈range (n+1))=>(byWeight n k g theta xs).d r)).div_const _
  dd r:=(HasDerivAt.fun_sum (fun k (_:k∈range (n+1))=>(byWeight n k g theta xs).dd r)).div_const _
theorem axial_product {n k:ℕ} (hn:0<n) (hk:k≤n) (g theta r:ℝ) (xs:List ℝ):
    (byWeight n k g theta xs).val r=
      Complex.exp (I*mag n k*(theta:ℂ)*(r:ℂ))*(xs.map (fun x=>transfer g (x*r) n k)).prod:=by
  simp only [byWeight,dite_eq_left (show 0<n ∧ k≤n from ⟨hn,hk⟩)]
  induction xs with
  | nil=>simp [strandPath,Path.phase,mag]
  | cons x xs hx=>simp [strandPath,Path.combine,Path.scaled,corner,hx];ring
theorem axial_face_hessian {n:ℕ} (hn:0<n) (g theta:ℝ) (xs:List ℝ):
    (face n g theta xs).val 0=1 ∧ (face n g theta xs).v 0=0 ∧
    (face n g theta xs).a 0= -((n:ℂ)*(n+2)/12)*(theta+g*xs.sum:ℝ)^2-
     (((n:ℂ)+2)*(1+(g:ℂ)^2)/6)*((xs.map (fun x=>x^2)).sum:ℝ):=by
  let s:ℂ:=(theta+g*xs.sum:ℝ)
  let b:ℂ:=((xs.map (fun x:ℝ=>x^2)).sum:ℝ)
  have ds(k:ℕ)(hk:k≤n):(byWeight n k g theta xs).val 0=1 ∧ (byWeight n k g theta xs).v 0=I*mag n k*s ∧
      (byWeight n k g theta xs).a 0-(byWeight n k g theta xs).v 0^2= -(leakage n k g:ℂ)*b:=by
    simpa [byWeight,hn,hk,Path.cumul,mag,s,b] using strand_data hn hk g theta xs
  refine ⟨(avg_congr n (fun k hk=>(ds k hk).1)).trans (avg_one n),?_,?_⟩
  · have he:(face n g theta xs).v 0=avg n (fun k=>(I*s)*mag n k):=avg_congr n (fun k hk=>by rw [(ds k hk).2.1];ring)
    rw [he,avg_scale,avg_mag,mul_zero]
  · have he:(face n g theta xs).a 0=avg n (fun k=>(-s^2)*(mag n k)^2+(-b)*(leakage n k g:ℂ)):=by
      apply avg_congr;intro k hk;obtain ⟨_,v,a⟩:=ds k hk;rw [v] at a
      linear_combination (norm:=(ring_nf;simp [Complex.I_sq] <;> ring)) a
    rw [he,avg_add,avg_scale,avg_scale,avg_square,avg_loss];dsimp [s,b];push_cast;ring
#print axioms axial_product
#print axioms axial_face_hessian
end LQG.Continuum.BoostJet
