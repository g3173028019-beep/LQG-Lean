import LQG.Canonical.VarTetra
import LQG.Geometry.ActualVolume

/-! Why the choice of *which* volume enters the Euclidean quantum shift
matters. At the regular four-valent parent the signed AL combination of
the four Gauss-related triple grasps uses all four constructively. Any
one upward child cone reverses exactly the triple away from its axis. -/
namespace LQG.Canonical.VarTetra.ALCones
noncomputable section
open Matrix Finset LQG.Geometry.FluxTetrahedron LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.ALFinite
def tri : E→Triple E:=![(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
def chirality:E→ℝ:=![-1,1,-1,1]
theorem enum : triples (ι:=E)=univ.image tri:=by decide
theorem tri_inj:Function.Injective tri:=by decide
theorem parent_det (k:E):jac (rawDir (tri k).1) (rawDir (tri k).2.1) (rawDir (tri k).2.2)=4*chirality k:=by
  fin_cases k <;> norm_num [tri,chirality,rawDir,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]
theorem child_det (d:ℝ) (i k:E):
    jac (rawCone d i (tri k).1) (rawCone d i (tri k).2.1) (rawCone d i (tri k).2.2)=
    (if i=k then -12 else 4)*chirality k*d^2:=by
  fin_cases i <;> fin_cases k <;>
    norm_num [tri,chirality,rawCone,rawDir,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail] <;> ring
theorem prescales (T:E→V) (c:E→ℝ) (hc:∀i,0<c i) (t:Triple E):
    orientation (fun i=>c i •T i) t=orientation T t:=by
  unfold orientation;rw [jac_scaled]
  have hp:0<c t.1*c t.2.1*c t.2.2:=mul_pos (mul_pos (hc _) (hc _)) (hc _)
  dsimp only;simp [mul_pos_iff_of_pos_left hp,mul_neg_iff,hp,hp.not_gt]
theorem original (k:E):orientation edge (tri k)=chirality k:=by
  rw [show edge=(fun i:E=>scale •rawDir i) from rfl,prescales rawDir _ (fun _=>scale_pos)]
  unfold orientation;rw [parent_det]
  fin_cases k <;> norm_num [chirality]
theorem deformed {e:ℝ} (he:0<e) (i k:E):
    orientation (child e i) (tri k)=if i=k then -chirality k else chirality k:=by
  let c (j:E):ℝ:=if i=j then scale else scale/coneScale e
  have cp:∀j,0<c j:=by intro j;unfold c;split <;> first |exact scale_pos| exact div_pos scale_pos (cone_pos _)
  rw [show child e i=(fun j=>c j •rawCone (e^2) i j) from rfl,prescales _ _ cp]
  unfold orientation;rw [child_det]
  have h:(0:ℝ)<(e^2)^2:=by positivity
  dsimp only;simp only [mul_pos_iff_of_pos_right h,mul_neg_iff,h,h.not_gt,and_false,and_true,false_or,or_false]
  fin_cases i <;> fin_cases k <;> norm_num [chirality,he.ne']
def signed (T:E→V):ℝ:=∑k,orientation T (tri k)*chirality k
theorem signed_original:signed edge=4:=by norm_num [signed, original,chirality,Fin.sum_univ_four]
theorem signed_deformed {e:ℝ} (he:0<e) (i:E):signed (child e i)=2:=by
  unfold signed;simp_rw [deformed he];fin_cases i <;> norm_num [chirality,Fin.sum_univ_four]

theorem q_eigen (n:E→ℕ) (w:SpinBasis n→ℂ) (r:ℝ)
    (hq:∀k,grasp (geomLegs n) (tri k)*ᵥw=((chirality k*r:ℝ):ℂ) •w) (T:E→V):
    actualQ n T*ᵥw=((signed T*r:ℝ):ℂ) •w:=by
  unfold actualQ raw signed
  rw [enum,Finset.sum_image (fun a _ b _ h=>tri_inj h),sum_mulVec]
  simp only [smul_mulVec,hq,smul_smul]
  rw [Finset.sum_mul,Complex.ofReal_sum,Finset.sum_smul]
  apply sum_congr rfl;intro i _;push_cast;rw [mul_assoc]
theorem volume_ratio {e:ℝ} (he:0<e) (i:E) (n:E→ℕ) (w:SpinBasis n→ℂ) (r κ:ℝ)
    (hq:∀k,grasp (geomLegs n) (tri k)*ᵥw=((chirality k*r:ℝ):ℂ) •w):
    Vop κ n edge*ᵥw=(shape κ (4*r):ℂ) •w ∧
      Vop κ n (child e i)*ᵥw=(shape κ (2*r):ℂ) •w:=by
  constructor
  · exact V_eigen _ _ _ _ _ (by simpa [signed_original] using q_eigen n w r hq edge)
  · exact V_eigen _ _ _ _ _ (by simpa [signed_deformed he] using q_eigen n w r hq (child e i))
#print axioms signed_original
#print axioms signed_deformed
#print axioms volume_ratio
end
end LQG.Canonical.VarTetra.ALCones
