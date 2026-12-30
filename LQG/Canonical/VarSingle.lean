import LQG.Canonical.VarInnerKink

/-! Actual point-amplitude of the electric-diffeomorphism part of one
regulated action, with all six ordered triples of kink labels included.
The test profile is affine in this local RNC patch; density components
of the lapse are numbers in that frame. The second action uses the
genuine squared-distance weights of the already-conical first child. -/
namespace LQG.Canonical.VarTetra
noncomputable section
open Matrix Finset Filter Topology LQG.Geometry.FluxTetrahedron
set_option backward.isDefEq.respectTransparency false

abbrev Orders:=Equiv.Perm (Fin 3)
def other (i:E) (j:Fin 3):E:=i+j.castSucc+1
theorem other_distinct : ∀i:E, Function.Injective (other i):=by decide
def arm (i:E) (σ:Orders) (k:Fin 3):=other i (σ k)
theorem diffArm (i:E) (σ:Orders) {a b:Fin 3} (h:a≠b):arm i σ a≠arm i σ b:=
    fun t=>h (σ.injective (other_distinct i t))
def mean (f:Orders→ℝ):ℝ:=(∑s,f s)/6
theorem mean_const (r:ℝ):mean (fun _=>r)=r:=by
  simp [mean,Fintype.card_perm,Nat.factorial]

def firstW (d:ℝ) (i:E) (σ:Orders):ℝ:=
  measuredWeight d (arm i σ 0) (arm i σ 1) (arm i σ 2)
theorem first_weight {d:ℝ} (hd:0<d) (hs:d<1/2) (i:E) (σ:Orders): firstW d i σ=weight d :=
   measured _ _ _ (diffArm _ _ (by decide)) (diffArm _ _ (by decide)) (diffArm _ _ (by decide)) hd hs

def nestedW (e:ℝ) (i:E) (d:ℝ) (j:E) (σ:Orders):ℝ:=
  generalWeight (child e i (arm j σ 0)) (child e i (arm j σ 1)) (child e i (arm j σ 2)) d

theorem nested_control {e:ℝ} (he:0<e) (hs:e<1/2) (i j:E) (σ:Orders):
   Tendsto (fun d=>(nestedW e i d j σ-1/4)/d) (𝓝[>] 0) (𝓝 0) ∧
   Tendsto (fun d=>nestedW e i d j σ) (𝓝[>] 0) (𝓝 (1/4)):=by
  let u:=child e i (arm j σ 0); let v:=child e i (arm j σ 1);let w:=child e i (arm j σ 2)
  obtain ⟨hp,hq⟩:=child_cos i _ _ (diffArm j σ (by decide : (0:Fin 3)≠1)) he hs
  have eq:=small_weight u v w (child_unit ..) (child_unit ..) (child_unit ..) hp hq
  constructor
  · apply (nearJet_limit (u ⬝ᵥ w) (v ⬝ᵥ w)).congr'
    filter_upwards [eq] with d hd
    change _=(generalWeight u v w d-1/4)/d;rw [hd]
  · exact ((nearW_limit _ _).mono_left nhdsWithin_le_nhds).congr' eq.symm

def f (p:V):ℝ:=1+p 0
def cH:ℝ:=3/(8*Real.pi)
def firstAction (lv m:ℝ) (p:V) (t:E→V) (W:ℝ→E→Orders→ℝ) (d:ℝ):ℝ:=
  cH*lv*m*∑j,mean (fun σ=>(W d j σ*f (p+d •t j)-(1/4)*f p)/d)

theorem point_limit (p v:V) {w:ℝ→ℝ}
    (hj:Tendsto (fun d=>(w d-1/4)/d) (𝓝[>] 0) (𝓝 0))
    (hw:Tendsto w (𝓝[>] 0) (𝓝 (1/4))):
    Tendsto (fun d=>(w d*f (p+d •v)-(1/4)*f p)/d) (𝓝[>] 0) (𝓝 ((1/4)*v 0)):=by
  have eq: (fun d=>(w d*f (p+d •v)-(1/4)*f p)/d)=ᶠ[𝓝[>] 0]
       fun d=>((w d-1/4)/d)*f p+w d*v 0:=by
    filter_upwards [self_mem_nhdsWithin] with d hd;unfold f
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];field_simp [ne_of_gt (show 0<d from hd)];ring
  have h:= (hj.mul_const (f p)).add (hw.mul_const (v 0))
  exact (by simpa using h : Tendsto _ _ _).congr' eq.symm

theorem displaced_limit (lv m:ℝ) (p:V) {e:ℝ} (he:0<e) (hs:e<1/2) (i:E):
  Tendsto (firstAction lv m p (child e i) (nestedW e i)) (𝓝[>] 0)
    (𝓝 (cH*lv*m*((1/4)*multiplier e*edge i 0))) :=by
  have atJ (j:E):Tendsto
      (fun d=>mean (fun σ=>(nestedW e i d j σ*f (p+d •child e i j)-(1/4)*f p)/d)) (𝓝[>] 0)
      (𝓝 (mean (fun _=>(1/4)*child e i j 0))):=by
    unfold mean
    apply Filter.Tendsto.div_const
    apply tendsto_finsetSum; intro σ _
    exact point_limit _ _ (nested_control he hs i j σ).1 (nested_control he hs i j σ).2
  have h:= ((tendsto_finsetSum (univ : Finset E) (fun j _=>atJ j)).const_mul (cH*lv*m))
  simp_rw [mean_const,←Finset.mul_sum,child_sum] at h
  unfold firstAction
  simpa only [mul_assoc] using h

#print axioms nested_control
#print axioms displaced_limit
end
end LQG.Canonical.VarTetra
