import LQG.Kinematics.AnalyticMeshWilsonActualComponents
import LQG.Kinematics.AnalyticMeshFiniteWilsonDensity
import LQG.Kinematics.AnalyticMeshRealKolmogorovAL
/-! Pinned Mathlib. For any finite graph, including disconnected or
singular configurations, the complete Gauss Hilbert space is the L²
closure of Wilson polynomials. The observables are genuine closed paths:
one, two, or three based loop factors in a *single* component at a time.
Products of readings from different components belong to the algebra;
one must never trace mixed holonomies based in different components. -/
noncomputable section
namespace LQG.Kinematics.Graph.ComponentWilson
open Set Topology MeasureTheory
open LQG.Kinematics.PetalOrientation (Spin)
open WilsonMatrix (code fromUnit fromUnit_code matrixTrace)
open WilsonMatrix.HiddenLink (quaternion quaternion_inv spin_mul from_quaternion)
open GeneralAnalyticAL (quat_one quat_injective)
variable {V E:Type}(G:Graph V E)
abbrev Native:=PetalOrientation.Graph V E
def graph:Native (V:=V) (E:=E):=⟨G.source,G.target⟩
abbrev Cmp:Type:=(graph G).Component
abbrev Ed (c:Cmp G):Type:={e:E//(graph G).label (G.source e)=c}
def matrixPath {s t:V}:(graph G).Walk s t→(E→SU2)→SU2
 | .nil _,_=>1
 | .forward e p,A=>matrixPath p A*A e
 | .backward e p,A=>matrixPath p A*(A e)⁻¹
theorem path_code {s t:V}(p:(graph G).Walk s t)(A:E→SU2):quaternion (matrixPath G p A)=p.val (quaternion∘A):=by
 induction p with
 | nil=>exact quat_one
 | forward e p ih=>change quaternion (_*_)=_;rw [spin_mul,ih];rfl
 | backward e p ih=>change quaternion (_*_)=_;rw [spin_mul,quaternion_inv,ih];rfl
theorem path_cont {s t:V}(p:(graph G).Walk s t):Continuous (matrixPath G p):=by
 induction p with
 | nil=>exact continuous_const
 | forward e p ih=>exact ih.mul (continuous_apply e)
 | backward e p ih=>exact ih.mul (continuous_apply e).inv
abbrev LoopWord (c:Cmp G):=WilsonQuotientDensity.Reading (Ed G c)
abbrev Index:=Σc:Cmp G,LoopWord G c
def loop (A:E→SU2){c:Cmp G}(e:Ed G c):SU2:=matrixPath G ((graph G).actualRoutes.closed e.val) A
def read (A:E→SU2)(q:Index G):ℂ:=match q with
 | ⟨_,.one e⟩=>(loop G A e).val.trace
 | ⟨_,.two e f⟩=>(loop G A e*loop G A f).val.trace
 | ⟨_,.three e f h⟩=>(loop G A e*loop G A f*loop G A h).val.trace
theorem continuous_read:Continuous (read G):=by
 apply continuous_pi; rintro ⟨c,q⟩
 have k (e:Ed G c):Continuous (fun A=>loop G A e):=path_cont G _
 cases q with
 | one i=>exact (continuous_subtypeVal.comp (k i)).matrix_trace
 | two i j=>exact (continuous_subtypeVal.comp ((k i).mul (k j))).matrix_trace
 | three i j l=>exact (continuous_subtypeVal.comp (((k i).mul (k j)).mul (k l))).matrix_trace
theorem loop_code (A:E→SU2){c:Cmp G}(e:Ed G c):
 quaternion (loop G A e)=(graph G).actualRoutes.petals (quaternion∘A) c e:=path_code G _ A
theorem graph_gauge_code (A B:E→SU2):
 (∃g:V→SU2,B=G.gauge g A) ↔ ∃k:V→Spin ℝ,quaternion∘B=(graph G).gauge k (quaternion∘A):=by
 constructor
 · rintro ⟨g,rfl⟩;refine ⟨quaternion∘g,funext (fun e=>?_)⟩
   simp only [Function.comp_apply,Graph.gauge,PetalOrientation.Graph.gauge,graph,spin_mul,quaternion_inv]
 · rintro ⟨k,eq⟩
   let g:V→SU2:=fun v=>fromUnit (k v).val (k v).property
   have id (v:V):quaternion (g v)=k v:=Subtype.ext (fromUnit_code ..)
   refine ⟨g,funext fun e=>quat_injective ?_⟩
   simp only [Graph.gauge,spin_mul,quaternion_inv,id]
   exact congrFun eq e
theorem read_fiber (A B:E→SU2):read G A=read G B ↔ ∃g:V→SU2,B=G.gauge g A:=by
 rw [graph_gauge_code,PetalOrientation.Graph.every_graph (by intro x y hx;linarith)]
 have bridge (c:Cmp G):WilsonMatrix.Short (fun e:Ed G c=>loop G A e) (fun e=>loop G B e) ↔
    PetalOrientation.Small (fun e=>((graph G).actualRoutes.petals (quaternion∘A) c e).val) (fun e=>((graph G).actualRoutes.petals (quaternion∘B) c e).val):=by
   rw [WilsonMatrix.short_codes]
   have a (e:Ed G c):code (loop G A e)=((graph G).actualRoutes.petals (quaternion∘A) c e).val:=congrArg Subtype.val (loop_code G A e)
   have b (e:Ed G c):code (loop G B e)=((graph G).actualRoutes.petals (quaternion∘B) c e).val:=congrArg Subtype.val (loop_code G B e)
   simp only [Function.comp_def,a,b]
 constructor
 · intro h c;exact (bridge c).mp ⟨fun i=>congrFun h ⟨c,.one i⟩,fun i j=>congrFun h ⟨c,.two i j⟩,fun i j k=>congrFun h ⟨c,.three i j k⟩⟩
 · intro h;funext ⟨c,q⟩;have s:=(bridge c).mpr (h c)
   cases q with
   | one i=>exact s.single i
   | two i j=>exact s.double i j
   | three i j k=>exact s.triple i j k
abbrev Image:=Set.range (read G)
def π:C(E→SU2,Image G):=⟨fun A=>⟨read G A,⟨A,rfl⟩⟩,(continuous_read G).subtype_mk _⟩
instance compact:CompactSpace (Image G):=isCompact_iff_compactSpace.mp (isCompact_range (continuous_read G))
theorem surj:Function.Surjective (π G):=by rintro ⟨_,A,rfl⟩;exact ⟨A,rfl⟩
theorem eq_iff (A B:E→SU2):π G A=π G B ↔ ∃g:V→SU2,B=G.gauge g A:=by
 rw [←read_fiber G];exact ⟨congrArg Subtype.val,Subtype.ext⟩
def coord (i:Index G):C(Image G,ℂ):=⟨fun q=>q.val i,(continuous_apply _).comp continuous_subtypeVal⟩
def polynomial:StarSubalgebra ℂ C(Image G,ℂ):=StarAlgebra.adjoin ℂ (Set.range (coord G))
theorem dense:Dense (polynomial G:Set C(Image G,ℂ)):=by
 have separates:(polynomial G).SeparatesPoints:=by
   intro x y ne;have k:∃i,x.val i≠y.val i:=by by_contra! h;exact ne (Subtype.ext (funext h))
   obtain ⟨i,hi⟩:=k;exact ⟨_,⟨coord G i,StarAlgebra.subset_adjoin ℂ _ ⟨i,rfl⟩,rfl⟩,hi⟩
 rw [dense_iff_closure_eq,←StarSubalgebra.topologicalClosure_coe,ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ separates];rfl
variable [Fintype E][Fintype V]
theorem descend (F:C(E→SU2,ℂ))(inv:G.GaugeInvariant F):∃y:C(Image G,ℂ),y.comp (π G)=F:=by
 let l:=Function.surjInv (surj G);have sec:=Function.rightInverse_surjInv (surj G)
 let f:=fun q:Image G=>F (l q)
 have same:f∘π G=F:=by
   funext x;obtain ⟨k,eq⟩:=(eq_iff G x (l (π G x))).1 (sec _).symm
   change F (l (π G x))=F x;rw [eq];exact inv _ _
 have quotient:IsQuotientMap (π G):=IsQuotientMap.of_surjective_continuous (surj G) (π G).continuous
 refine ⟨⟨f,quotient.continuous_iff.mpr (by rw [same];exact F.continuous)⟩,ContinuousMap.ext (congrFun same)⟩
def state (f:C(Image G,ℂ)):G.gaussSpace:=
 let y:=f.comp (π G)
 have h:G.GaugeInvariant y:=fun A g=>congrArg f ((eq_iff G A (G.gauge g A)).2 ⟨g,rfl⟩).symm
 ⟨embed y,by rw [←G.gaussMean_fix h];exact G.embed_gauss_mem y⟩
theorem dense_states:DenseRange (fun f:polynomial G=>state G f):=by
 let Y:=Set.range (fun f:polynomial G=>state G f)
 have continuousState:Continuous (state G):=Continuous.subtype_mk _ (embed.continuous.comp (ContinuousMap.continuous_precomp _))
 have cover:∀p:cylindricalPolynomial E,G.polynomialState p∈closure Y:=by
   intro p;obtain ⟨f,eq⟩:=descend G (G.gaussMean p) (G.gaussMean_invariant p)
   have z:state G f∈closure Y:=continuousState.map_mem_closure (dense G f) (fun x hx=>⟨⟨x,hx⟩,rfl⟩)
   have same:state G f=G.polynomialState p:=by apply Subtype.ext;exact congrArg embed eq
   rwa [same] at z
 intro ψ
 apply isClosed_closure.closure_subset_iff.mpr (fun x hx=>by obtain ⟨p,rfl⟩:=hx;exact cover p)
 exact G.gauge_polynomial_L2_total ψ
#print axioms read_fiber
#print axioms dense_states
end LQG.Kinematics.Graph.ComponentWilson
