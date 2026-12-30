import LQG.Canonical.LorentzianVertexSign
import LQG.Canonical.LorentzianInverseWedge
/-! Embedding masks checked on the actual tangent vectors. Graph-preserving
Lorentzian vertex spectrum for the two standard vertex-volume choices:
even a configuration in which all triples are transverse can be killed by
the AL inverse-volume ordering. No such null occurs with graph-projective
RS and the nonzero integer-incidence curvature coefficient. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.ActualVolume LQG.Geometry.FourVolumeRegularizations LQG.Geometry.FluxTetrahedron
open LQG.Canonical.VarTetra.Realized (volume root3)
open LQG.Canonical.CoarseTetra.Full (whole_AL whole_RS)
open scoped MatrixOrder ComplexOrder
def gram2 (x y:V):ℝ:=(x ⬝ᵥ x)*(y ⬝ᵥ y)-(x ⬝ᵥ y)^2
def embedded (A:Mat B) (X:Fin 4→V) (count:ℝ):Mat B:=
  ∑i:Fin 4,∑j∈univ.erase i,if 0<gram2 (X i) (X j) then sandwiched A count i j else 0
theorem transverse (i j:Fin 4) (hi:i≠j):
    0<gram2 (zeroEmbedding i) (zeroEmbedding j) ∧ 0<gram2 (maximalEmbedding i) (maximalEmbedding j):=by
  fin_cases i <;> fin_cases j <;> first | exact (hi rfl).elim |
    norm_num [gram2,zeroEmbedding,maximalEmbedding,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
theorem no_masked (A:Mat B) (X:Fin 4→V) (count:ℝ) (h:∀i j,i≠j→0<gram2 (X i) (X j)):
    embedded A X count=hLor A count:=by
  unfold embedded hLor
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j hj
  rw [if_pos (h i j (mem_erase.mp hj).1.symm)]
theorem physical_RS (κ count:ℝ) {w:B→ℂ} (hw:gauss leg w):
    hLor (RSvolume κ n) count*ᵥw=((coefficient count/volume κ:ℝ):ℂ) •w:=
  ordered_node _ (LQG.Canonical.VarTetra.Realized.herm κ n) _ (Real.sqrt_nonneg _) (whole_RS κ) count hw
theorem physical_AL (κ count:ℝ) (X:Fin 4→V) {w:B→ℂ} (hw:gauss leg w):
    hLor (Vop κ n X) count*ᵥw=((coefficient count/Real.sqrt (κ^3*(|sigma X| * root3/4)/8):ℝ):ℂ) •w:=by
  have h:(Vop κ n X).IsHermitian:=by simpa only [sub_zero] using (V_positive κ n X).isHermitian
  exact ordered_node _ h _ (Real.sqrt_nonneg _) (whole_AL κ X) count hw
theorem null_and_live {κ:ℝ} (hk:0<κ) (m:ℕ) (hm : 0 < m) {w:B→ℂ} (hw:gauss leg w) (hn:w≠0):
    embedded (Vop κ n zeroEmbedding) zeroEmbedding m*ᵥw=0 ∧
    embedded (RSvolume κ n) zeroEmbedding m*ᵥw≠0 ∧
    embedded (Vop κ n maximalEmbedding) maximalEmbedding m*ᵥw=embedded (RSvolume κ n) maximalEmbedding m*ᵥw:=by
  simp only [no_masked _ zeroEmbedding _ (fun i j h=>(transverse i j h).1),
    no_masked _ maximalEmbedding _ (fun i j h=>(transverse i j h).2),physical_RS κ _ hw,
    physical_AL κ _ _ hw,zero_sigma,maximal_sigma]
  have hc:coefficient m≠0:=by
    by_cases H:m≤8
    · exact ((incidence_sign m hm).1.mpr H).ne'
    · exact ((incidence_sign m hm).2.mpr (by omega)).ne
  have hs:(4:ℝ)*root3/4=root3:=by ring
  refine ⟨by simp,smul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hc (LQG.Canonical.VarTetra.Realized.volume_pos hk).ne')) hn,?_⟩
  simp [volume,abs_of_pos,hs]
#print axioms transverse
#print axioms physical_RS
#print axioms physical_AL
#print axioms null_and_live
end
end LQG.Canonical.WedgeDynamics
