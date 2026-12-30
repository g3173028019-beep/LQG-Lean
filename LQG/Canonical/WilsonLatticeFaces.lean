import LQG.Canonical.WilsonVacuumMoments

/-! Complete unit-xy plaquette family on the three-dimensional cubic
lattice; neighboring elementary faces can share a boundary edge. An exact
center flip of a single link separates distinct Wilson traces without
any false pairwise-independence assumption on the full holonomies. -/
noncomputable section
namespace LQG.Canonical.Plaquette.Lattice
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Cubic LQG.Kinematics.Graph.Infinite
open MeasureTheory MeasureTheory.Measure Matrix

abbrev Eμ := edgeLaw Edge
def xlink (p : Vertex) : Edge := (0,p)
def ylink (p : Vertex) : Edge := (1,p)
def steps (p:Vertex) : Fin 4→Edge := ![xlink p,ylink (next 0 p),xlink (next 1 p),ylink p]

theorem not_next (p:Vertex) (i:Fin 3) : p ≠ next i p := by
  intro h; have a:=congrFun h i; simp [next] at a

theorem steps_inj (p:Vertex) : Function.Injective (steps p) := by
  intro i j h; fin_cases i <;> fin_cases j <;>
    simp_all [steps,xlink,ylink,not_next,Ne.symm (not_next p 1),Ne.symm (not_next p 0)]

def loop (p : Vertex) (a : Config) : SU2 :=
  a (xlink p)*(a (ylink (next 0 p))*((a (xlink (next 1 p)))⁻¹*(a (ylink p))⁻¹))

theorem law (p:Vertex) : MeasurePreserving (loop p) Eμ H := by
  have h:=signed_haar 3 ⟨steps p,steps_inj p⟩ Cubic.reversed
  convert h using 1
  funext a; simp [loop,ordered,orient,Cubic.reversed,steps]

def W (p:Vertex) (a:Config) := halfTrace (loop p a)
theorem contW (p:Vertex) : Continuous (W p) := by
  have hf : Continuous halfTrace := by simpa only [funext measured_half] using LQG.Continuum.MatrixClass.continuous_su2HalfTr
  apply hf.comp; unfold loop; fun_prop

def Z : SU2 := Lightlike.SU2.negOne
theorem half_flip (g:SU2) : halfTrace (Z*g) = -halfTrace g := by
  change ((Z.val*g.val).trace.re)/2=_
  rw [show Z.val=(-1:M2) from Lightlike.SU2.negOne_coe]; simp [halfTrace]; ring

def flip (k:Edge) (a:Config) (e:Edge) : SU2 := (if e=k then Z else 1)*a e
theorem flip_haar (k:Edge) : MeasurePreserving (flip k) Eμ Eμ := by
  let T (e:Edge) (g:SU2) := (if e=k then Z else 1)*g
  have h (e:Edge) : MeasurePreserving (T e) H H := measurePreserving_mul_left H _
  refine ⟨measurable_pi_iff.mpr (fun e=>(h e).measurable.comp (measurable_pi_apply e)),?_⟩
  change (edgeLaw Edge).map (fun a e=>T e (a e))=_
  rw [infinitePi_map_pi (fun _:Edge=>H) (fun e=>(h e).measurable)]; simp_rw [(h _).map_eq]

theorem flips_own (p:Vertex) (a:Config) : W p (flip (xlink p) a) = -W p a := by
  have op : loop p (flip (xlink p) a)=Z*loop p a := by
    simp [loop,flip,xlink,ylink,Ne.symm (not_next p 1),mul_assoc]
  unfold W; rw [op,half_flip]

theorem fixes_other {p q:Vertex} (h:p≠q) (ht:p≠next 1 q) (a:Config) :
    W q (flip (xlink p) a)=W q a := by
  simp [W,loop,flip,xlink,ylink,Ne.symm h,Ne.symm ht]

private theorem disjointBottom {p q:Vertex} (h:p≠q) (ht:p≠next 1 q) :
    ∫ a,W p a * W q a ∂Eμ=0 := by
  let φ:=fun a:Config=>W p a*W q a
  have hc : Continuous φ :=(contW _).mul (contW _)
  have hm:=integral_map (flip_haar (xlink p)).measurable.aemeasurable
    (hc.aestronglyMeasurable (μ:=Eμ.map (flip (xlink p))))
  rw [(flip_haar _).map_eq] at hm
  change (∫ a,φ a ∂Eμ)=(∫ a,W p (flip (xlink p) a)*W q (flip (xlink p) a) ∂Eμ) at hm
  simp only [flips_own,fixes_other h ht,neg_mul,integral_neg] at hm
  change (∫ a,W p a*W q a ∂Eμ) = -(∫ a,W p a*W q a ∂Eμ) at hm
  linarith

theorem faces_orthogonal {p q:Vertex} (h:p≠q) : ∫ a,W p a*W q a ∂Eμ=0 := by
  by_cases ht : p=next 1 q
  · have hs : q≠next 1 p := by
      intro hh; have z:=congrFun hh 1; rw [ht] at z; simp [next] at z; omega
    simpa only [mul_comm] using disjointBottom (Ne.symm h) hs
  · exact disjointBottom h ht

#print axioms law
#print axioms faces_orthogonal
end LQG.Canonical.Plaquette.Lattice
