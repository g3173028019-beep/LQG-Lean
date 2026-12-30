import LQG.Continuum.HanTemporalBond
import LQG.Continuum.HanEvenTimeHaar
/-! Exact product of the two physical Lorentz seam kernels and two
identical signed interior amplitudes on any finite cyclic temporal lattice
of **even** length. Internal time plaquettes are not left out. -/
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem assembled_lo (k:ℕ)(X Y:HalfVolume S k)(i:Fin (k+1)):
 sectionAt (assembleClock k (X,Y)) (lo k i)=cutLayer X i:=by funext a;exact clock_lo ..
theorem assembled_hi (k:ℕ)(X Y:HalfVolume S k)(i:Fin (k+1)):
 sectionAt (assembleClock k (X,Y)) (hi k i)=mirror (cutLayer Y i):=by funext a;exact clock_hi ..
theorem left_seam (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):
 bond D A l g X (mirror Y)=seam D A l g false X Y:=by rw [bond_seam,mirror_involutive]
theorem right_seam (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:Layer S):
 bond D A l g (mirror Y) X=seam D A l g true Y X:=by rw [bond_seam,double_mirror];rfl
def interior (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(X:HalfVolume S k):ℂ:=
 ∏i:Fin k,bond D A l g (cutLayer X i.castSucc) (cutLayer X i.succ)
def slabWeight (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(X:HalfVolume S k):ℂ:=
 (∏i:Fin (k+1),spatial D A l g (cutLayer X i))*interior k D A l g X
theorem outward (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:HalfVolume S k):
 (∏i:Fin (k+1),bond D A l g (cutLayer X i) (sectionAt (assembleClock k (X,Y)) (lo k i+1)))=
 interior k D A l g X*seam D A l g false (cutLayer X (Fin.last k)) (cutLayer Y (Fin.last k)):=by
  rw [Fin.prod_univ_castSucc];simp only [lo_advance,far_seam,assembled_lo,assembled_hi,left_seam,interior]
theorem inward (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(X Y:HalfVolume S k):
 (∏i:Fin (k+1),bond D A l g (mirror (cutLayer Y i)) (sectionAt (assembleClock k (X,Y)) (hi k i+1)))=
 seam D A l g true (cutLayer Y 0) (cutLayer X 0)*interior k D A l g Y:=by
  rw [Fin.prod_univ_succ];simp only [hi_advance,wrap_seam,assembled_lo,assembled_hi,right_seam,bond_reverse D ha p,interior]
def cyclicKernel (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(X Y:HalfVolume S k):ℂ:=
 fullModel (directions D (1:Clock k)) A l g (assembleClock k (X,Y))
theorem both_slabs (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(X Y:HalfVolume S k):
 cyclicKernel k D A l g X Y=slabWeight k D A l g X*slabWeight k D A l g Y*
  (seam D A l g false (cutLayer X (Fin.last k)) (cutLayer Y (Fin.last k))*
   seam D A l g true (cutLayer Y 0) (cutLayer X 0)):=by
  unfold cyclicKernel;rw [orbit_action,split_clock_product]
  simp only [Finset.prod_mul_distrib,assembled_lo,assembled_hi,spatial_mirror]
  rw [outward,inward k D ha p];unfold slabWeight;ring
theorem cut_cont (k:ℕ)(i:Fin (k+1)):Continuous (fun X:HalfVolume S k=>cutLayer X i):=continuous_pi (fun a=>continuous_apply (a,i))
theorem slab_cont (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):Continuous (slabWeight k D A l g):=by
  unfold slabWeight interior;apply Continuous.mul
  · apply continuous_finsetProd;intro i _;exact (spatial_cont D A l g).comp (cut_cont k i)
  · apply continuous_finsetProd;intro i _
    change Continuous ((Function.uncurry (bond D A l g)) ∘ (fun X:HalfVolume S k=>(cutLayer X i.castSucc,cutLayer X i.succ)))
    exact (bond_cont D ha p g).comp ((cut_cont (S:=S) k i.castSucc).prodMk (cut_cont (S:=S) k i.succ))
theorem slab_real (k:ℕ)(D:Fin 3→S)(A:ℕ)(l g:ℝ)(X:HalfVolume S k):conj (slabWeight k D A l g X)=slabWeight k D A l g X:=by
  simp only [slabWeight,interior,map_prod,map_mul,bond_real];change (∏i,star (spatial D A l g (cutLayer X i)))*_=_
  simp only [spatial_real]
theorem cyclic_gram (k:ℕ)(D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ):PD (cyclicKernel k D A l g):=by
  let w:C(HalfVolume S k,ℂ):=⟨slabWeight k D A l g,slab_cont k D ha p g⟩
  let U:=gram_pull (seam_PD D ha p g false) _ (cut_cont k (Fin.last k))
  let V:=gram_pull (flip_PD (seam_PD D ha p g true)) _ (cut_cont k 0)
  have e:cyclicKernel k D A l g=(fun X Y=>(w X*conj (w Y))*(seam D A l g false (cutLayer X (Fin.last k)) (cutLayer Y (Fin.last k))*seam D A l g true (cutLayer Y 0) (cutLayer X 0))):=by
    funext X Y;change _=(slabWeight k D A l g X*conj (slabWeight k D A l g Y))*_;rw [slab_real];exact both_slabs k D ha p g X Y
  rw [e];exact mul_PD (atom w) (mul_PD U V)
#print axioms both_slabs
#print axioms cyclic_gram
end LQG.Continuum.HanReflect
