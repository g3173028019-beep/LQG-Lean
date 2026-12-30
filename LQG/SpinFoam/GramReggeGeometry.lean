import LQG.SpinFoam.ReggeThirtyTwoFrames
import LQG.SpinFoam.GeometricHessian
/-! General nondegenerate Lorentzian boundary sector. All conditions
are finite geometric/representation tests on a given stationary
boundary, not assumptions about exterior integrals or a Hessian. The
spatial part of a parity-reversed timelike normal changes sign, and
a strictly positive rapidity Gram minor therefore separates the two
orientations directly in the physical group, without a benchmark number. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set GroupHessian Finset SpinLift Benchmark
open scoped ComplexConjugate Topology
noncomputable section
def Regular(γ:ℝ)(D:VertexDatum):Prop:=
  D.frame 0=1 ∧ (∀e,0<D.twoSpin e) ∧ (∀i,Even (degree D.twoSpin i)) ∧
  StationaryData (shiftLabel γ 0 D) D ∧ ∀i j:Fin 4,i≠j→0<rapidityGram D.frame i j
abbrev GramSector(γ:ℝ):={D:VertexDatum // Regular γ D}
namespace GramSector
variable {γ:ℝ}
abbrev D(S:GramSector γ):VertexDatum:=S.val
theorem base(S:GramSector γ):S.D.frame 0=1:=S.2.1
theorem pos(S:GramSector γ):∀e,0<S.D.twoSpin e:=S.2.2.1
theorem admissible(S:GramSector γ):∀i,Even (degree S.D.twoSpin i):=S.2.2.2.1
theorem stationary(S:GramSector γ):StationaryData (shiftLabel γ 0 S.D) S.D:=S.2.2.2.2.1
theorem triangle(S:GramSector γ):∀i j:Fin 4,i≠j→0<rapidityGram S.D.frame i j:=S.2.2.2.2.2
def calibrated(γ:ℝ):GramSector γ:=⟨data,benchmark_base,benchmark_positive,benchmark_admissible,Benchmark.stationary γ,benchmark_all_grams⟩
theorem sat(S:GramSector γ)(e:Face):faceRatio S.D e=1:=(faceRatio_saturated S.D e).mpr ((rate_eq_one S.D).mp S.stationary.maximal e (S.pos e).ne')
attribute [local irreducible] rapidityGram
theorem cover(S:GramSector γ):RapidityCover S.D.frame:=by
  intro i;by_cases z:i=0
  · subst i;exact ⟨0,1,by decide,Or.inl rfl,S.triangle 0 1 (by decide)⟩
  · refine ⟨0,i,?_,Or.inr rfl,?_⟩
    · omega
    · exact S.triangle 0 i (Ne.symm z)
def ref(S:GramSector γ)(o:Bool)(i:Fin 4):Frame:=if o then parityFrame (S.D.frame i.succ) else S.D.frame i.succ
def center(S:GramSector γ)(t:LiftIndex):Fin 4→Frame:=lifts (S.ref t.1) t.2
theorem spatial_adj(A:Mat2):(readNormal A.adjugate).2= -(readNormal A).2:=by
  ext <;>simp [readNormal,Matrix.adjugate_fin_two,Matrix.of_apply] <;>ring
theorem parity_spatial(X:Frame):(normalAt (parityFrame X)).2= -(normalAt X).2:=by
  have h:boostGram (parityFrame X)=(boostGram X).adjugate:=congrArg (fun G:Frame=>G.val) (parityGramFrame X)
  unfold normalAt;rw [h,spatial_adj]
theorem spatial_zero_if_gram_fixed(X:Frame)(eq:boostGram (parityFrame X)=boostGram X):(normalAt X).2=0:=by
  have h:(normalAt (parityFrame X)).2=(normalAt X).2:=congrArg (fun H:Mat2=>(readNormal H).2) eq
  rw [parity_spatial] at h
  rcases e:(normalAt X).2 with ⟨x,y,z⟩;rw [e] at h
  have a: -x=x:=congrArg Prod.fst h
  have b: -y=y:=congrArg (fun t:Spatial=>t.2.1) h
  have c: -z=z:=congrArg (fun t:Spatial=>t.2.2) h
  exact Prod.ext (by change x=0;linarith) (Prod.ext (by change y=0;linarith) (by change z=0;linarith))
theorem separating_node(S:GramSector γ):boostGram (parityFrame (S.D.frame 1))≠boostGram (S.D.frame 1):=by
  intro e;have z:=spatial_zero_if_gram_fixed _ e
  have g:=S.triangle 0 1 (by decide)
  unfold rapidityGram at g
  rw [←covariant_area,S.base] at g
  simp only [inv_one,one_mul] at g
  change 0<areaSq (normalAt (S.D.frame 1)).2 (normalAt (S.D.frame 2)).2 at g
  rw [z] at g;simpa [areaSq,eu] using g
theorem injective(S:GramSector γ):Function.Injective S.center:=by
  rintro ⟨o,a⟩ ⟨v,b⟩ eq
  have H:=congrArg (fun G:Fin 4→Frame=>boostGram (G 0)) eq
  change boostGram (S.ref o 0*centralFrame (a 0))=boostGram (S.ref v 0*centralFrame (b 0)) at H
  simp only [sign_gram] at H
  cases o <;>cases v
  · exact congrArg (Prod.mk false) (lifts_injective _ eq)
  · exact False.elim (S.separating_node H.symm)
  · exact False.elim (S.separating_node H)
  · exact congrArg (Prod.mk true) (lifts_injective _ eq)
theorem only_centers(S:GramSector γ)(G:Fin 4→Frame)(zero:cost (corner S.D) (drawing (first G))=0):
   G∈Set.range S.center:=by
  have h:=complete_pair (all_angles_match S.D S.sat S.stationary.spinor) (compact_axes S.D) S.triangle (first G) ⟨first0 _,zero_matched S.D (first0 _) zero⟩
  have ctr(a:Tet):centre S.D.frame a=S.D.frame a:=by simp [centre,S.base]
  rcases h with left|right
  · have pair(i:Fin 4):∃b:Bool,G i=S.ref false i*centralFrame b:=(signed_lift ..).mp (by simpa only [firstFree,ctr,ref,Bool.false_eq_true,if_false] using left i.succ)
    choose b H using pair;exact ⟨(false,b),funext (fun i=>(H i).symm)⟩
  · have pair(i:Fin 4):∃b:Bool,G i=S.ref true i*centralFrame b:=(signed_lift ..).mp (by simpa only [firstFree,ctr,ref,if_true] using right i.succ)
    choose b H using pair;exact ⟨(true,b),funext (fun i=>(H i).symm)⟩
#print axioms separating_node
#print axioms only_centers
end GramSector
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
