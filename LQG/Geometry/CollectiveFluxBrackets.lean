import LQG.Geometry.FluxCommutatorKernel
/-! Exact commutator for partial fluxes over potentially overlapping
sets of magnetic constituents. The right-hand side is the flux on the
actual shared sites, including its sign; disjoint regions commute. -/
namespace LQG.Geometry.CollectiveFluxBrackets
open Lean.Grind
open LQG.Geometry.FluxCommutatorKernel LQG.Geometry.CollectiveMagneticPolynomial
open LQG.Geometry.NamedMagneticPauli LQG.Geometry.PhysicalPauliPermutations
open LQG.Geometry.LabeledPauliEdges
variable {A R:Type} [DecidableEq A] [CommRing R]

def flux (i:R) : List A→Axis→Wf A R→Wf A R
  | [],_,_=>fun _=>0
  | p::t,k,f=>fun s=>one i p k f s+flux i t k f s
def fluxExpr : List A→Axis→Op A R
  | [],_=>.smul 0 .id
  | a::t,k=>.add (.atSite a k) (fluxExpr t k)
def meet (i:R) (V:List A) : List A→Axis→Axis→Wf A R→Wf A R
  | [],_,_,_=>fun _=>0
  | p::t,k,l,f=>fun s=>(if p∈V then cross i p k l f s else 0)+meet i V t k l f s

theorem actual_axis (i:R) (v:List A) (k:Axis) (f:Wf A R) :
    eval i (fluxExpr v k) f=flux i v k f := by
  induction v with
  | nil=>funext s;simp [eval,fluxExpr,flux];grind
  | cons p t ih=>funext s;simp only [eval,fluxExpr,flux,ih]
theorem supported_axis (g v:List A) (h:∀p,p∈v→p∈g) (k:Axis) : supported (R:=R) g (fluxExpr v k) := by
  induction v with
  | nil=>trivial
  | cons p t ih=>exact ⟨h p (.head _),ih (fun q hq=>h q (.tail _ hq))⟩

theorem linear (i:R) (v:List A) (k:Axis) (a b:R) (f h:Wf A R) :
    flux i v k (mix a b f h)=mix a b (flux i v k f) (flux i v k h) := by
  rw [←actual_axis,eval_lin,actual_axis,actual_axis]
theorem flux_add (i:R) (v:List A) (k:Axis) (f h:Wf A R) :
    flux i v k (fun s=>f s+h s)=fun s=>flux i v k f s+flux i v k h s := by
  have e:mix 1 1 f h=fun s=>f s+h s:=by funext s;unfold mix;grind
  have hi:=linear i v k 1 1 f h;rw [e] at hi;funext s;rw [hi];unfold mix;grind
theorem flux_sub (i:R) (v:List A) (k:Axis) (f h:Wf A R) :
    flux i v k (fun s=>f s-h s)=fun s=>flux i v k f s-flux i v k h s := by
  have e:mix 1 (-1) f h=fun s=>f s-h s:=by funext s;unfold mix;grind
  have hi:=linear i v k 1 (-1) f h;rw [e] at hi;funext s;rw [hi];unfold mix;grind
theorem flux_scale (i:R) (v:List A) (k:Axis) (a:R) (f:Wf A R) :
    flux i v k (fun s=>a*f s)=fun s=>a*flux i v k f s := by
  have e:mix a 0 f f=fun s=>a*f s:=by funext s;unfold mix;grind
  have hi:=linear i v k a 0 f f;rw [e] at hi;funext s;rw [hi];unfold mix;grind
theorem one_add (i:R) (p:A) (k:Axis) (f h:Wf A R) :
    one i p k (fun s=>f s+h s)=fun s=>one i p k f s+one i p k h s := by
  funext s;simp only [explicit_one];grind

theorem site_region (i:R) (hi:i*i= -1) (p:A) (v:List A) (hd:v.Nodup) (k l:Axis) (f:Wf A R) (s:Config A) :
    one i p k (flux i v l f) s-flux i v l (one i p k f) s=
      if p∈v then 2*i*cross i p k l f s else 0 := by
  induction v with
  | nil=>simp only [flux,explicit_one,List.not_mem_nil,ite_false];grind
  | cons q v ih=>
    have hn:=List.nodup_cons.mp hd;have hp:=ih hn.2
    have hq:=bracket i hi p q k l f s
    simp only [flux,one_add,List.mem_cons]
    by_cases e:p=q
    · subst q;simp [hn.1] at hp ⊢;simp at hq;grind
    · simp [e] at hq ⊢;split at hp <;> simp_all <;> grind

/-- F=2 J on each region. [F_U^k,F_V^l]=2i epsilon_(klm)F_(U∩V)^m
in the shared region. This is a wavefunction identity, before averaging. -/
theorem overlap_bracket (i:R) (hi:i*i= -1) (u v:List A) (hd:v.Nodup) (k l:Axis) (f:Wf A R) (s:Config A) :
    flux i u k (flux i v l f) s-flux i v l (flux i u k f) s=2*i*meet i v u k l f s := by
  induction u with
  | nil=>
    have e:(fun s:Config A=>(0:R)*f s)=fun _=>0:=by funext s;grind
    have h:=flux_scale i v l 0 f;rw [e] at h
    simp only [flux,meet,h];grind
  | cons p t ih=>
    have hp:=site_region i hi p v hd k l f s
    simp only [flux,flux_add,meet];by_cases he:p∈v <;> simp [he] at hp ⊢ <;> grind

theorem separate (i:R) (hi:i*i= -1) (u v:List A) (hd:v.Nodup)
    (h:∀p,p∈u→p∉v) (k l:Axis) (f:Wf A R) :
    flux i u k (flux i v l f)=flux i v l (flux i u k f) := by
  funext s
  have e:meet i v u k l f s=0:=by
    induction u with
    | nil=>rfl
    | cons p u ih=>simp only [meet,ite_eq_right (h p (.head _)),ih (fun q hq=>h q (.tail _ hq))];grind
  have hh:=overlap_bracket i hi u v hd k l f s;rw [e] at hh;grind

#print axioms overlap_bracket
#print axioms separate
end LQG.Geometry.CollectiveFluxBrackets
