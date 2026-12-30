import LQG.Canonical.ChildArrowhead
/-! The third vacuum moment first sees the child's genuine Lorentzian
diagonal. Only the first child layer can take part in a length-three
walk leaving and returning to the no-loop vertex. Numbers below are
proved for the specific unaveraged zero/one-loop matrix. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def input:Amp:=(1,0)
theorem old_packet (κ:ℝ) (w:B→ℂ):packet κ w input=vacuum w:=by simp [packet,input,vacuum]
theorem old_overlap (κ:ℝ) (v w:B→ℂ) (a:Amp):
    star (vacuum v) ⬝ᵥpacket κ w a=a.1*(star v ⬝ᵥw):=by
  simp [vacuum,packet,Function.star_sumElim,sumElim_dotProduct_sumElim,dotProduct_smul]
theorem vacuum_power (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (n:ℕ) (x y:B→ℂ) (hy:gauss leg y):
    star (vacuum x) ⬝ᵥ((constraint β κ₁ κ₄ κ₆ c₄ c₆)^n*ᵥvacuum y)=
    (((arrow β κ₁ κ₄ κ₆ c₄ c₆)^[n] input).1)*(star x ⬝ᵥy):=by
  rw [←old_packet κ₁ y,all_powers _ _ _ _ _ _ _ hy,old_overlap]
theorem bsum (κ:ℝ):(∑k:Fin 3,b2 κ k)=((12*κ^2:ℝ):ℂ):=by
  norm_num [Fin.sum_univ_three,b2,mass];ring
theorem dsum (β κ₁ κ₆ c₆:ℝ):(∑k:Fin 3,b2 κ₁ k*dval β κ₆ c₆ k)=
    ((12*κ₁^2*scale β κ₆*average c₆:ℝ):ℂ):=by
  have h:=weighted_levels c₆
  simp only [Fin.sum_univ_three] at h ⊢;unfold b2 dval;push_cast
  linear_combination (norm:=ring) ((κ₁:ℂ)^2*(scale β κ₆:ℂ))*h
theorem third (β κ₁ κ₄ κ₆ c₄ c₆:ℝ) (w:B→ℂ) (hw:gauss leg w) (unit:star w ⬝ᵥw=1):
    star (vacuum w) ⬝ᵥ((constraint β κ₁ κ₄ κ₆ c₄ c₆)^3*ᵥvacuum w)=
      ((l0 β κ₄ c₄)^3+24*l0 β κ₄ c₄*κ₁^2+12*κ₁^2*scale β κ₆*average c₆:ℝ):=by
  rw [vacuum_power _ _ _ _ _ _ _ _ _ hw,unit,mul_one]
  calc
    _=(l0 β κ₄ c₄:ℂ)^3+2*(l0 β κ₄ c₄:ℂ)*(∑k:Fin 3,b2 κ₁ k)+∑k:Fin 3,b2 κ₁ k*dval β κ₆ c₆ k:=by
      simp [Function.iterate_succ_apply',arrow,input,Fin.sum_univ_three];ring
    _=_:=by rw [bsum,dsum];push_cast;ring
#print axioms vacuum_power
#print axioms third
end
end LQG.Canonical.ChildOpen
