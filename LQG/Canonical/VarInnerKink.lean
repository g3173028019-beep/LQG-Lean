import LQG.Canonical.VarCone
import LQG.Canonical.VarKink

/-! Second-generation kink placements on a nearly collinear child
require a DIFFERENT placement from the initial regular tetrahedron:
radii 2δ², δ², δ⁸. The acute, noncoincident rays force a different
ordering of the distances. The actual squared ratio divided difference
still gives (w−1/4)/δ → 0; no uniform bound as the parent collapses is
assumed, matching the ordered limits of the source. -/
namespace LQG.Canonical.VarTetra
noncomputable section
open Matrix Finset Filter Topology LQG.Geometry.FluxTetrahedron

def nearW (A B:ℝ) (d:ℝ):ℝ:=(1-2*B*d^6+d^12)/(4-4*A*d^6+d^12)
def nearJet (A B:ℝ) (d:ℝ):ℝ:=d^5*(-8*B+4*A+3*d^6)/(4*(4-4*A*d^6+d^12))

theorem near_jet_exact (A B d:ℝ) (h:d≠0) (den:4-4*A*d^6+d^12≠0):
   (nearW A B d-1/4)/d=nearJet A B d:=by
  unfold nearW nearJet
  apply (div_eq_div_iff h (mul_ne_zero (by norm_num) den)).2
  have cancel (x y:ℝ) (hy:y≠0):(x/y-1/4)*(4*y)=4*x-y:=by field_simp
  rw [cancel _ _ den];ring

theorem nearW_limit (A B:ℝ):Tendsto (nearW A B) (𝓝 0) (𝓝 (1/4)):=by
  have hc:ContinuousAt (nearW A B) 0:= by unfold nearW;fun_prop (disch:=norm_num)
  simpa [nearW] using hc.tendsto

theorem nearJet_limit (A B:ℝ):Tendsto (fun d=>(nearW A B d-1/4)/d) (𝓝[>] 0) (𝓝 0):=by
  have dcont:ContinuousAt (fun d:ℝ=>4-4*A*d^6+d^12) 0:=by fun_prop
  have den:∀ᶠ d in 𝓝 0,4-4*A*d^6+d^12≠0:=dcont.eventually_ne (by norm_num)
  have hv:ContinuousAt (nearJet A B) 0:=by unfold nearJet;fun_prop (disch:=norm_num)
  have hl:Tendsto (nearJet A B) (𝓝[>] 0) (𝓝 0):=by simpa [nearJet] using (hv.tendsto.mono_left nhdsWithin_le_nhds)
  apply hl.congr';filter_upwards [den.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hd hp
  exact (near_jet_exact _ _ _ (ne_of_gt hp) hd).symm

def generalWeight (u v w:V) (d:ℝ):ℝ:=
  let p:V:=(2*d^2) •u
  let q:V:=d^2 •v
  let r:V:=d^8 •w
  (Real.sqrt (min (sqD q r) (min (sqD p r) (sqD p q)))/
   Real.sqrt (max (sqD q r) (max (sqD p r) (sqD p q))))^2

theorem unit_dist (u v:V) (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1) (r s:ℝ):
    sqD (r •u) (s •v)=r^2+s^2-2*r*s*(u ⬝ᵥ v):=by
  simp [sqD,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,hu,hv,dotProduct_comm v u];ring

theorem small_weight (u v w:V) (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1) (hw:w ⬝ᵥ w=1)
    (hp:1/4<u ⬝ᵥ v) (hq:u ⬝ᵥ v<1):
    generalWeight u v w =ᶠ[𝓝[>] 0] nearW (u ⬝ᵥ w) (v ⬝ᵥ w) :=by
  let a:ℝ:=5-4*(u ⬝ᵥ v)
  let b (d:ℝ):ℝ:=4-4*(u ⬝ᵥ w)*d^6+d^12
  let c (d:ℝ):ℝ:=1-2*(v ⬝ᵥ w)*d^6+d^12
  have ab:a<b 0:=by dsimp [a,b];norm_num;linarith
  have ca:c 0<a:=by dsimp [a,c];norm_num;linarith
  have cb:ContinuousAt b 0:=by dsimp [b];fun_prop
  have cc:ContinuousAt c 0:=by dsimp [c];fun_prop
  have ab':∀ᶠ d in 𝓝 0,a<b d:=continuousAt_const.eventually_lt cb ab
  have ca':∀ᶠ d in 𝓝 0,c d<a:=cc.eventually_lt continuousAt_const ca
  have pc:∀ᶠ d in 𝓝 0,0<c d:=continuousAt_const.eventually_lt cc (by norm_num [c])
  filter_upwards [ab'.filter_mono nhdsWithin_le_nhds,ca'.filter_mono nhdsWithin_le_nhds,pc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hb hc hp hd
  have hd':0<d:=hd
  have dz:0<d^4:=pow_pos hd' _
  have pq:sqD ((2*d^2) •u) (d^2 •v)=d^4*a:=by rw [unit_dist _ _ hu hv];dsimp [a];ring
  have pr:sqD ((2*d^2) •u) (d^8 •w)=d^4*b d:=by rw [unit_dist _ _ hu hw];dsimp [b];ring
  have qr:sqD (d^2 •v) (d^8 •w)=d^4*c d:=by rw [unit_dist _ _ hv hw];dsimp [c];ring
  have h₁:=mul_lt_mul_of_pos_left hc dz
  have h₂:=mul_lt_mul_of_pos_left hb dz
  unfold generalWeight;dsimp only
  rw [pq,pr,qr,min_eq_right h₂.le,min_eq_left h₁.le,max_eq_left h₂.le,max_eq_right (h₁.trans h₂).le,div_pow,
    Real.sq_sqrt (mul_pos dz hp).le,Real.sq_sqrt (mul_pos dz ((hp.trans hc).trans hb)).le]
  change d^4*c d/(d^4*b d)=c d/b d
  rw [mul_div_mul_left _ _ dz.ne']

#print axioms small_weight
#print axioms nearJet_limit
end
end LQG.Canonical.VarTetra
