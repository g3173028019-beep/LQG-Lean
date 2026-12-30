import LQG.Continuum.HanFiniteGramFeatures
import LQG.Continuum.HanLorentzTimeReflection
/-! Every finite Han crossing-plaquette kernel, at arbitrary positive
fugacity and Immirzi coupling, is a finite Gram polynomial in the *actual
measured* two-wedge half-layer matrices. Higher-spin powers are retained. -/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar BoostJet BoostRadial HanFace LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.Kinematics.Graph
variable {X:Type*}[TopologicalSpace X]
def hs {n:ℕ}(A B:MSpin n):ℂ:=(A*Bᴴ).trace/((n:ℂ)+1)
theorem matrix_gram {n:ℕ}(A:X→MSpin n)(h:Continuous A):PD (fun x y=>hs (A x) (A y)):=by
  let c:ℝ:=((n:ℝ)+1)⁻¹
  let u(k:MagIx n×MagIx n):C(X,ℂ):=⟨fun x=>A x k.1 k.2,h.matrix_elem k.1 k.2⟩
  refine ⟨MagIx n×MagIx n,inferInstance,fun _=>c,u,fun _=>by dsimp [c];positivity,?_⟩
  intro x y;dsimp only
  rw [Fintype.sum_prod_type]
  unfold hs Matrix.trace Matrix.diag
  rw [Finset.sum_div];apply sum_congr rfl;intro i _
  rw [Matrix.mul_apply,Finset.sum_div];apply sum_congr rfl;intro j _
  change A x i j*((A y)ᴴ j i)/((n:ℂ)+1)=(c:ℂ)*A x i j*conj (A y i j)
  simp only [Matrix.conjTranspose_apply,Complex.star_def,c,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,div_eq_mul_inv];ring
theorem observe_gram {A:ℕ}(ha:3 ≤ A){l:ℝ}(hl:0<l)(F:Fin A→X→X→ℂ)(h:∀i,PD (F i)):
 PD (fun x y=>observe A l (fun i=>F i x y)):=by
  have H:=sum_PD (states A) (fun N x y=>(weight l N:ℂ)*∏i:Fin A,(F i x y)^(N i).val) (fun N _=>
    scale_PD (product_PD univ (fun i x y=>(F i x y)^(N i).val) (fun i _=>pow_PD (h i) (N i).val)) (positive_weight hl N).le)
  have fin:=scale_PD H (inv_nonneg.mpr (positive_partition hl ha).le)
  convert fin using 1
  funext x y;unfold observe;push_cast;ring
variable {S:Type*}[AddCommGroup S][Fintype S]
theorem entry_mat (g:ℝ)(n:ℕ)(x:S)(i j:Half):Continuous (fun Y:Layer S=>matAt g n (Y x) i j):=by
  have c:Continuous (phi g n):=continuous_matrix (physical_entry_cont _ _)
  exact c.comp ((pinned_cont x i).inv.mul (pinned_cont x j))
theorem side_cont (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(v:S)(b:Bool):Continuous (side D g n j v b):=
 (entry_mat g n v _ _).matrix_mul (entry_mat g n (v+D j) _ _)
def crossing (D:Fin 3→S)(A:ℕ)(l g:ℝ)(v:S)(j:Fin 3)(b:Bool)(X Y:Layer S):ℂ:=
 observe A l (fun i=>hs (side D g (i.val+1) j v b X) (side D g (i.val+1) j v b Y))
theorem crossing_gram (D:Fin 3→S){A:ℕ}(ha:3 ≤ A){l:ℝ}(hl:0<l)(g:ℝ)(v:S)(j:Fin 3)(b:Bool):PD (crossing D A l g v j b):=
 observe_gram ha hl _ (fun i=>matrix_gram _ (side_cont D g (i.val+1) j v b))
#print axioms matrix_gram
#print axioms crossing_gram
end LQG.Continuum.HanReflect
