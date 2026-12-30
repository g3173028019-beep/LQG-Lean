import LQG.Canonical.ChangingSpinUpperResolvent
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
open scoped InnerProductSpace LinearPMap
theorem maximal_graph(g:ℝ)(u y:H): (u,y)∈G g ↔ ∀p:Word,y p=inner ℂ (column g p) u:=by
  refine ⟨fun h p=>closed_row g h p,?_⟩;intro rows
  let z:=spectralZ 0 1
  let f:=y-z •u
  obtain ⟨v,hv⟩:=all_sources g 0 1 (by norm_num) f
  have zr:z.im≠0:=by simp [z,spectralZ]
  have diff:∀p:Word,inner ℂ (column g p) (u-v)=z*(u-v) p:=by
    intro p;have a:=closed_row g hv p
    change z*v p+(y p-z*u p)=inner ℂ (column g p) v at a
    rw [inner_sub_right,←rows p,←a]
    change y p-(z*v p+(y p-z*u p))=z*(u p-v p);ring
  have eq:u=v:=sub_eq_zero.mp (no_deficiency g zr (u-v) diff)
  subst v
  have same:z •u+f=y:=by dsimp [f];abel
  change (u,z •u+f)∈G g at hv;rwa [same] at hv
theorem coreket_domain(g:ℝ)(p:Word):∃k:(Hclosed g).domain,(k:H)=ket p ∧ Hclosed g k=column g p:=by
  apply ((Hclosed g).mem_graph_iff (x:=(ket p,column g p))).mp
  rw [actual_graph];exact graph_ket g p
theorem closed_dense(g:ℝ):Dense ((Hclosed g).domain:Set H):=by
  let M:Submodule ℂ H:=(Hclosed g).domain
  have orth:Mᗮ=⊥:=by
    apply (Submodule.eq_bot_iff _).mpr;intro u hu
    apply lp.ext;funext p;change u p=0
    obtain ⟨k,hk,_⟩:=coreket_domain g p
    have e:=Submodule.inner_right_of_mem_orthogonal (show (k:H)∈M from k.property) hu
    rwa [hk,ket_eval] at e
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change M.topologicalClosure=⊤;rw [←M.orthogonal_orthogonal_eq_closure,orth,Submodule.bot_orthogonal_eq_top]
theorem closed_formal(g:ℝ):(Hclosed g).IsFormalAdjoint (Hclosed g):=by
  intro a b
  let x:H×H:=((a:H),Hclosed g a);let y:H×H:=((b:H),Hclosed g b)
  have hx:x∈G g:=by rw [←actual_graph];exact (Hclosed g).mem_graph a
  have hy:y∈G g:=by rw [←actual_graph];exact (Hclosed g).mem_graph b
  have h:Set.EqOn (fun q:(H×H)×(H×H)=>inner ℂ q.1.2 q.2.1) (fun q=>inner ℂ q.1.1 q.2.2) (closure ((graph g) ×ˢ (graph g))):=by
    apply CoreClosure.extend <;>first | fun_prop | skip
    rintro ⟨a',b'⟩ ⟨ha,hb⟩; obtain ⟨f,ef⟩:=ha; obtain ⟨w,ew⟩:=hb; change (synth f,vertex g f)=a' at ef; change (synth w,vertex g w)=b' at ew; subst a';subst b';exact core_sym g f w
  apply h (x:=(x,y));rw [closure_prod_eq];exact ⟨(G_spec g _).mp hx,(G_spec g _).mp hy⟩
theorem self_adjoint(g:ℝ):IsSelfAdjoint (Hclosed g):=by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((closed_formal g).le_adjoint (closed_dense g))
  let T:=Hclosed g
  have get(v:T.adjoint.domain):∃k:T.domain,(k:H)=(v:H) ∧ T k=T.adjoint v:=by
    apply (T.mem_graph_iff (x:=((v:H),T.adjoint v))).mp
    change ((v:H),T.adjoint v)∈(Hclosed g).graph
    rw [actual_graph,maximal_graph];intro p
    obtain ⟨k,hk,kv⟩:=coreket_domain g p
    have eq:inner ℂ (Hclosed g k) (v:H)=inner ℂ (k:H) (T.adjoint v):=
      (LinearPMap.adjoint_isFormalAdjoint (closed_dense g)).symm k v
    rw [kv,hk,ket_eval] at eq;exact eq.symm
  refine ⟨?_,?_⟩
  · intro x hx;obtain ⟨k,e,_⟩:=get ⟨x,hx⟩; change (k:H)=x at e; rw [←e];exact k.property
  · intro v w ev;obtain ⟨k,e,eq⟩:=get v
    have ew:k=w:=Subtype.ext (e.trans ev)
    rw [←eq,ew]
#print axioms maximal_graph
#print axioms self_adjoint
end
end LQG.Canonical.ChangingSpinTree
