import Init.Grind

/-! Finite algebra for the true minimal-spin Lorentz link norm and a
spin-uniform K5 noncompact tree majorant with unit compact Haar factors. -/
namespace LQG.Continuum.EPRLUniformAxialCap

/-- Explicit comparison at positive j; the j=0 spherical link must
not be included in the uniform pure exponential estimate. -/
theorem nonzero_spin_cap_constant (j : Rat) (h : 1/2≤j) :
 2*j+1≤4*j := by grind

theorem axial_phase_denominator (g z : Rat) :
 (1+z)^2+(g*(1-z))^2=1+g^2+2*(1-g^2)*z+(1+g^2)*z^2 := by grind

def oneTreeRadial (a : Rat) := 2/(a*(a^2-4))
theorem K5_uniform_tree_constants :
 (4/10:Rat)*(5/2)=1 ∧ oneTreeRadial (5/2)=16/45 ∧
 (oneTreeRadial (5/2))^4=65536/4100625 := by decide +kernel

theorem longest_edge_cost (d ab ac ad ae bc bd be cd ce de : Rat)
 (h0 : 0≤cd) (h1 : 0≤ce) (h2 : 0≤de) (hd : d=ab)
 (hc : d≤ac+bc) (ha : d≤ad+bd) (hb : d≤ae+be) :
 4*d≤ab+ac+ad+ae+bc+bd+be+cd+ce+de := by grind

theorem complete_graph_uniform_escape_margin (e : Rat) (h : e<1/5) :
 2<(5/2)*(1-e) := by grind
#print axioms longest_edge_cost
#print axioms K5_uniform_tree_constants
end LQG.Continuum.EPRLUniformAxialCap