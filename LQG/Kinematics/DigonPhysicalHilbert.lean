import LQG.Kinematics.DigonOrbitCounting
/-! Completion of full-atlas spatial averaging on the entire two-carrier
Gauss sector, not just a preassigned placement orbit. Distinct embedded
kinematical states are indexed by footprints; the reduced labels are their
actual spatial orbits and nonzero SU(2) spin. No knot-classification claim. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL Finset MeasureTheory
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
abbrev Placement:=Set.range foot
def body (p:Placement):Lens:=Classical.choose p.property
theorem body_spec (p:Placement):foot (body p)=p.val:=Classical.choose_spec p.property
abbrev Label:=ℕ×Placement
abbrev Observable:=ℕ×TypeOf
abbrev Packet:=Label→₀ℂ
abbrev ReducedH:=lp (fun _:Observable=>ℂ) 2
def state (i:Label):SpinChart.fixed:=ket i.1 (body i.2)
def forget (i:Label):Observable:=(i.1,kind (body i.2))
theorem kin_orthonormal:Orthonormal ℂ state:=by
  rw [orthonormal_iff_ite];rintro ⟨m,a⟩ ⟨n,b⟩
  have same:shape (body a)=shape (body b) ↔ a=b:=by
    constructor
    · intro h;apply Subtype.ext;exact (body_spec a).symm.trans ((Foot.ext h).trans (body_spec b))
    · rintro rfl;rfl
  simp only [state,gram,same,Prod.mk.injEq]
theorem onto:Function.Surjective forget:=by
  rintro ⟨j,⟨c,⟨L,rfl⟩⟩⟩
  let x:Placement:=⟨foot L,Set.mem_range_self L⟩
  use (j,x);refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext;change classOf (body x)=classOf L
    exact congrArg (Quotient.mk (MulAction.orbitRel Symmetry.G Foot)) (body_spec x)
def basis (k:Observable):ReducedH:=lp.single 2 k 1
def reduce:Packet→ₗ[ℂ]ReducedH:=Finsupp.linearCombination ℂ (fun k:Label=>basis (forget k))
def form (u v:Packet):ℂ:=∑i∈u.support,∑j∈v.support,star (u i)*v j*(∑'q:Q (body i.2),inner ℂ (moved i.1 (body i.2) q) (state j))
theorem basis_gram (i j:Observable):inner ℂ (basis i) (basis j)=(if i=j then 1 else 0):=by
  unfold basis;rw [lp.inner_single_left,lp.coeFn_single,RCLike.inner_apply]
  by_cases e:i=j
  · simp [e]
  · simp [e,Pi.single_eq_of_ne]
theorem form_eq (u v:Packet):form u v=inner ℂ (reduce u) (reduce v):=by
  have kernel (i j:Label):(∑'q:Q (body i.2),inner ℂ (moved i.1 (body i.2) q) (state j))=inner ℂ (basis (forget i)) (basis (forget j)):=by
    rw [state,(counted ..).tsum_eq,basis_gram];simp only [forget,Prod.mk.injEq]
  unfold form;simp_rw [kernel];symm
  simp only [reduce,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,mul_assoc,Complex.star_def]
  rw [Finset.sum_comm];simp_rw [mul_left_comm (v _) ((starRingEnd ℂ) (u _))]
theorem reduce_at (u:Packet) (o:Observable):reduce u o=∑i∈u.support,(if forget i=o then u i else 0):=by
  simp only [reduce,Finsupp.linearCombination_apply,Finsupp.sum,lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,basis,lp.coeFn_single,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _;by_cases e:forget i=o
  · simp [e]
  · simp [e,Pi.single_eq_of_ne (Ne.symm e)]
theorem null_space (u:Packet):form u u=0 ↔ ∀o:Observable,∑i∈u.support,(if forget i=o then u i else 0)=0:=by
  rw [form_eq,inner_self_eq_zero];constructor
  · intro h o;rw [←reduce_at,h];rfl
  · intro h;ext o;change reduce u o=0;rw [reduce_at];exact h o
theorem completion:(LinearMap.range reduce).topologicalClosure=⊤:=by
  apply (LinearMap.range reduce).topologicalClosure_eq_top_iff.mpr;apply bot_unique;intro v h
  ext o;change v o=0
  obtain ⟨i,e⟩:=onto o
  have mem:basis o∈LinearMap.range reduce:=⟨Finsupp.single i 1,by simp [reduce,e]⟩
  have z:inner ℂ (lp.single 2 o (1:ℂ)) v=0:=(Submodule.mem_orthogonal _ _).mp h _ mem
  simpa [lp.inner_single_left,RCLike.inner_apply] using z
#print axioms kin_orthonormal
#print axioms form_eq
#print axioms null_space
#print axioms completion
end LQG.Kinematics.Graph.Curved.Atlas.Digon

