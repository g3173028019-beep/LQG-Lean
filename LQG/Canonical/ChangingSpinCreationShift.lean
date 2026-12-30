import LQG.Canonical.ChangingSpinSymmetry
/-! Exact graph-word shift: append an *oldest* minus creation at the
bare j=1/2 graph, thereby embedding a complete identical forward tree.
S is an isometry of the actual ℓ² history space, not a classical
translation of the terminal spin or of the most recent word letter. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
def step(p:Word):Word:=p++[false]
theorem step_injective:Function.Injective step:=List.append_left_injective _
@[simp] theorem step_root:step []=[false]:=rfl
@[simp] theorem step_cons(b:Bool)(p:Word):step (b::p)=b::step p:=rfl
@[simp] theorem spin_step(p:Word):twice (step p)=twice p:=by
  induction p with
  | nil=>rfl
  | cons b p ih=>cases b <;>simp [twice,ih]
theorem rates_step(g:ℝ)(p:Word)(b:Bool):diag g (step p)=diag g p ∧ hop (step p) b=hop p b:=by
  have sc:spin (step p)=spin p:=congrArg (fun j:ℕ=>(j:ℝ)/2) (spin_step p)
  have et:eta (step p)=eta p:=congrArg (max (1:ℝ)) sc
  have oo:omega (step p)=omega p:=congrArg (fun j:ℝ=>if j<1 then (-1/2:ℝ) else -2) sc
  have zz:zeta (step p)=zeta p:=congrArg (fun j:ℝ=>Real.sqrt (j*(j+1))/(2*Real.sqrt (2*j+1))) et
  constructor
  · exact congrArg (fun j:ℝ=>g*Real.sqrt (j*(j+1))) sc
  · unfold hop;rw [zz,oo,et]
theorem ortho_step:Orthonormal ℂ (fun p:Word=>ket (step p)):=by
  rw [orthonormal_iff_ite];intro p q
  rw [ket_inner];simp only [step_injective.eq_iff]
def S:H→ₗᵢ[ℂ]H:=ortho_step.orthogonalFamily.linearIsometry
@[simp] theorem S_ket(p:Word):S (ket p)=ket (step p):=by
  rw [S,ket,OrthogonalFamily.linearIsometry_apply_single,LinearIsometry.toSpanSingleton_apply,one_smul]
theorem S_parent(p:Word):parent (step p)=S (parent p)+(if p=[] then (dn:ℂ) • ket [] else 0):=by
  cases p with
  | nil=>
    change (hop [] false:ℂ) •ket []=S 0+_
    rw [map_zero,if_pos rfl,zero_add]
    exact congrArg (fun a:ℝ=>(a:ℂ) •ket []) ((spine_rates 0 0).2.2)
  | cons b s=>
    change (hop (step s) b:ℂ) •ket (step s)=S ((hop s b:ℂ) •ket s)+_
    rw [(rates_step 0 s b).2,map_smul,S_ket,if_neg (by simp),add_zero]
theorem commutator_column(g:ℝ)(p:Word):column g (step p)=S (column g p)+
    (if p=[] then (dn:ℂ) •ket [] else 0):=by
  obtain ⟨d',p'⟩:=rates_step g p true
  rw [column,column,d',p',(rates_step g p false).2,S_parent]
  simp only [map_add,map_smul,S_ket,step_cons];abel
def shiftCore:(Word→₀ℂ)→ₗ[ℂ](Word→₀ℂ):=Finsupp.lmapDomain ℂ ℂ step
@[simp] theorem shift_single(p:Word)(c:ℂ):shiftCore (Finsupp.single p c)=Finsupp.single (step p) c:=by
  simp [shiftCore]
theorem synth_shift(f:Word→₀ℂ):synth (shiftCore f)=S (synth f):=by
  have h:synth.comp shiftCore=S.toLinearMap.comp synth:=by
    apply Finsupp.lhom_ext;intro p c
    simp [synth,shiftCore]
  exact LinearMap.congr_fun h f
#print axioms ortho_step
#print axioms commutator_column
#print axioms synth_shift
end
end LQG.Canonical.ChangingSpinTree
