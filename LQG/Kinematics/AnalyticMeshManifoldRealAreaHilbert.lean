import LQG.Kinematics.AnalyticMeshManifoldRealPatches
import LQG.Kinematics.PolymerWilsonReferenceRealHaar
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Basic
/-! Pinned standard-complex-Hilbert adapter (source; not a native receipt).
Real chart disks, the matrix SU(2) spin-Casimir square root and a
genuine HilbertBasis / bounded operator with no countability constraint.
The global identification of arbitrary embedded AL spin networks, and
the Wilson density hypothesis in this representation, are separate. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.ManifoldReal
open AtlasGeom RealEdges LQG.Kinematics.Graph.Spin
open LQG.Kinematics.PetalOrientation.WilsonReference.Copy.AllSpin
open LQG.Kinematics.Graph.MaterialWilson
open scoped InnerProductSpace
variable {I H W:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def codeC (z:ℂ):ℝ×ℝ:=(z.re,z.im)
def valC (z:ℝ×ℝ):ℂ:=⟨z.1,z.2⟩
theorem decodeC (z:ℂ):valC (codeC z)=z:=rfl
def hilbertModes (b:HilbertBasis I ℂ H)(v:I):Modes I H ℝ where
 origin:=0
 vacuum:=v
 mode:=b
 pair x y:=codeC (inner ℂ x y)
 rscale r x:=(r:ℂ) • x
 cscale c x:=valC c • x
 real_left r x y:=by rw [inner_smul_left];simp [codeC,AtlasGeom.realScale]
 zero_right x:=by simp [codeC]
 total x y eq:=by
   apply b.repr.injective;ext i
   rw [b.repr_apply_apply,b.repr_apply_apply]
   exact congrArg valC (eq i)
 vac_column c i:=by
   classical
   rw [inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
   by_cases eq:i=v <;> simp [eq,codeC,valC]
def trueDistance:HilbertDistance H ℝ where
 d:=dist
 nn:=dist_nonneg
 sep _ _:=dist_eq_zero.mp
 rev:=dist_comm
 tri:=dist_triangle
def wilsonCyclic (b:HilbertBasis I ℂ H)(v:I)(M:W→H→L[ℂ]H)
 (cyclic:Dense (Set.range (fun w=>M w (b v)))):WilsonCyclic W (hilbertModes b v) where
 multiply w x:=M w x
 scalar w c x:=(M w).map_smul _ _
 distance:=trueDistance
 scaleBound c:=⟨‖valC c‖,norm_nonneg _,dist_smul_le _⟩
 total x r rp:=by
   obtain ⟨y,⟨w,rfl⟩,near⟩:=Metric.mem_closure_iff.mp (cyclic x) r rp
   exact ⟨w,near⟩
theorem real_spectrum (n:ℕ):(casimirArea real_complete).a n=Real.sqrt (Area.rad n):=by
 let A:=casimirArea real_complete
 have e:=A.eigen n;have positive:=A.nn n
 have h:=realSpectrum.eigen n;have s:=Real.sqrt_nonneg (Area.rad n)
 change 4*Real.sqrt (Area.rad n)*Real.sqrt (Area.rad n)=_ at h
 apply (sq_eq_sq₀ positive s).mp
 nlinarith only [e,h]
variable {E:Type} [Fintype E]
/-- A physical SU(2) Peter--Weyl matrix mode, not a scalar weight
postulate. The domain membership is part of the assertion. -/
theorem quantum_singleton (e:E)(j:E→Label):
 ∃h:PW.state E j∈(Area.observable {e} 1).domain,
 Area.observable {e} 1 ⟨PW.state E j,h⟩=(((casimirArea real_complete).a (j e).twiceJ :ℝ):ℂ) • PW.state E j:=by
 obtain ⟨h,eq⟩:=Area.mode_spectrum {e} 1 j
 exact ⟨h,by simpa only [Area.weight,Finset.sum_singleton,one_mul,real_spectrum] using eq⟩
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
theorem commutant_on_hilbert (b:HilbertBasis I ℂ H)(v:I)(Mop:W→H→L[ℂ]H)
 (cyclic:Dense (Set.range (fun w=>Mop w (b v))))
 (A:SpatialArea (realPatches (M:=M)) (hilbertModes b v) real_complete)(Z:ZeroObservables A)(T:H→L[ℂ]H)
 (fixArea:∀s x,T (Z.apply s x)=Z.apply s (T x))(fixWilson:∀w x,T (Mop w x)=Mop w (T x)):
 ∀x,T x=inner ℂ (b v) (T (b v)) • x:=by
 intro x
 have h:=scalar_commutant topHoods A Z (wilsonCyclic b v Mop cyclic) T ⟨‖T‖,norm_nonneg _,T.dist_le_opNorm⟩ fixArea fixWilson
 exact congrFun h x
#print axioms quantum_singleton
#print axioms commutant_on_hilbert
end LQG.Kinematics.AnalyticMesh.ManifoldReal

