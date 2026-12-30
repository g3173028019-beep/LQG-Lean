import LQG.Phenomenology.QuantumDensityVolumeLaw

/-! # Born profile for a coherent complex superposition of volumes
The preparation is a vector of the physical lattice Hilbert space, not an
independently postulated spectral weight. Real and imaginary amplitudes
are synthesized from the true Jacobi columns of the ordered density. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityFlux
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section

def prepared (a:C(ℝ,ℝ)):Hilb:=transfer a (eye 0)
def packet (a b:C(ℝ,ℝ)):Hilb:=prepared a+I • prepared b

theorem filtered_entry (a b f:C(ℝ,ℝ)):
    inner ℂ (prepared a) (transfer f (prepared b))=transfer (a*f*b) (eye 0) 0:=by
  have hs (u v:Hilb):inner ℂ (transfer a u) v=inner ℂ u (transfer a v):=trans_symmetric a _ _
  rw [prepared,prepared,hs,eye_test,map_mul,map_mul];rfl

theorem packet_entry (a b f:C(ℝ,ℝ)):
    inner ℂ (packet a b) (transfer f (packet a b))=transfer (f*(a^2+b^2)) (eye 0) 0:=by
  have hc:b*f*a=a*f*b:=by ring
  have he:f*(a^2+b^2)=a*f*a+b*f*b:=by ring
  simp only [packet,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      filtered_entry,Complex.conj_I,hc,he]
  change _=transfer (a*f*a) (eye 0) 0+transfer (b*f*b) (eye 0) 0
  linear_combination -(transfer (b*f*b) (eye 0) 0)*Complex.I_sq

theorem packet_observable (a b f:C(ℝ,ℝ)):
    (inner ℂ (packet a b) (transfer f (packet a b))).re=∫x:ℝ,f x*(a x^2+b x^2)*profile x:=by
  rw [packet_entry];have h:=measured_site 0 (f*(a^2+b^2));simpa [siteProfile,poly] using h

def bandPoly {ι:Type*}[Fintype ι](n:ι→ℕ)(a:ι→ℝ):C(ℝ,ℝ):= ∑j,a j • poly (n j)

theorem prepared_sum {ι:Type*}[Fintype ι](n:ι→ℕ)(a:ι→ℝ):
    prepared (bandPoly n a)=∑j,a j • eye (n j):=by
  classical
  unfold prepared bandPoly
  have H (t:Finset ι):transfer (∑j∈t,a j • poly (n j)) (eye 0)=∑j∈t,a j • eye (n j):=by
    induction t using Finset.induction_on with
    | empty=>simp
    | insert j t hj ih=>
      rw [sum_insert hj,sum_insert hj,map_add,map_smul]
      change a j • transfer (poly (n j)) (eye 0)+transfer _ (eye 0)=_
      rw [site_preparation,ih]
  exact H _

theorem complex_superposition {ι:Type*}[Fintype ι](n:ι→ℕ)(a:ι→ℂ):
    packet (bandPoly n (fun j=>(a j).re)) (bandPoly n (fun j=>(a j).im))=∑j,a j • eye (n j):=by
  unfold packet;rw [prepared_sum,prepared_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _
  rw [←Complex.coe_smul,←Complex.coe_smul,smul_smul,←add_smul,mul_comm Complex.I,Complex.re_add_im]

theorem finite_state_observable {ι:Type*}[Fintype ι](n:ι→ℕ)(a:ι→ℂ)(f:C(ℝ,ℝ)):
    (inner ℂ (∑j,a j • eye (n j)) (transfer f (∑j,a j • eye (n j)))).re=
      ∫x:ℝ,f x*((bandPoly n (fun j=>(a j).re) x)^2+(bandPoly n (fun j=>(a j).im) x)^2)*profile x:=by
  rw [←complex_superposition n a];exact packet_observable _ _ _

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.finite_state_observable
