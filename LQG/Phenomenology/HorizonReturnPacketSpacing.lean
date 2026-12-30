import LQG.Phenomenology.HorizonVacuumAreaBands

/-! # Two genuine returning puncture packets can have arbitrarily close costs
The two smallest pairs have costs 2u√3 and 2u√8. Explicit finite
nonnegative multiplicities generate two allowed vacuum loops separated in
area by any prescribed positive resolution. This elementary construction
does not presume a smooth area spectrum, including at finite level k≥2. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

def Returns (k:ℕ)(u:ℝ)(hu:0<u)(b:ℝ):Prop:=
  ∀ (A W:ℝ),0≤W→shellCount k u hu (A-b) W 0≤shellCount k u hu A W 0

theorem color_pair_returns {k a:ℕ}(ha:0<a)(hak:a≤k){u:ℝ}(hu:0<u):
    Returns k u hu (2*colorArea u a):=by
  intro A W hW
  have e:=insert_edge_shell (c:=0) (a:=a) (j:=0) ha hak (Nat.zero_le _) (A:=A) hu hW
  have f:=insert_edge_shell (c:=a) (a:=a) (j:=0) ha hak (Nat.zero_le _) (A:=A-colorArea u a) hu hW
  simp only [output,low,max_self,min_self,tsub_self,mul_zero,max_zero,min_zero,tsub_zero,add_zero] at e f
  rw [show A-2*colorArea u a=(A-colorArea u a)-colorArea u a by ring];exact f.trans e

theorem Returns.add {k:ℕ}{u x y:ℝ}{hu:0<u}(hx:Returns k u hu x)(hy:Returns k u hu y):
    Returns k u hu (x+y):=by
  intro A W hW;rw [←sub_sub];exact (hy (A-x) W hW).trans (hx A W hW)

theorem Returns.multiple {k:ℕ}{u x:ℝ}{hu:0<u}(hx:Returns k u hu x)(n:ℕ):
    Returns k u hu ((n:ℝ)*x):=by
  induction n with
  | zero=>intro A W _;simp
  | succ n ih=>rw [Nat.cast_succ,add_mul,one_mul];exact ih.add hx

private def multiples : ℕ→ℕ×ℕ
  | 0=>(1,0)
  | n+1=>let (p,q):=multiples n;(5*p+12*q,2*p+5*q)

private theorem packet_relation (n:ℕ):
    ((multiples n).1:ℝ)-sqrt 6*(multiples n).2=(5-2*sqrt 6)^n:=by
  induction n with
  | zero=>simp [multiples]
  | succ n ih=>
    simp only [multiples,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ih ⊢
    rw [pow_succ,←ih];linear_combination -2*((multiples n).2:ℝ)*(Real.sq_sqrt (by norm_num : (0:ℝ)≤6))

theorem arbitrary_packet_spacing {u W:ℝ}(hu:0<u)(hW:0<W):
    ∃x y:ℝ,0<y-x ∧ y-x≤W ∧ ∀ k:ℕ,2≤k→Returns k u hu x ∧ Returns k u hu y:=by
  let h:=2*colorArea u 1;let b:=2*colorArea u 2
  have hh:0<h:=band_pos hu
  have rel:3*b=2*h*sqrt 6:=by
    have h₆:sqrt 6=sqrt 3*sqrt 2:=by rw [←Real.sqrt_mul (by norm_num)];norm_num
    have h₈:sqrt 8=2*sqrt 2:=by rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num)];norm_num
    unfold h b colorArea;norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] 
    rw [h₆,h₈]
    linear_combination -4*u*sqrt 2*(Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
  let r:=5-2*sqrt 6
  have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have hp:0<r:=by unfold r;nlinarith only [hs,Real.sqrt_nonneg 6]
  have h₁:r<1:=by unfold r;nlinarith only [hs,Real.sqrt_nonneg 6]
  have hdec: Tendsto (fun n:ℕ=>2*h*r^n) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h₁).const_mul (2*h)
  obtain ⟨n,hn⟩:=(hdec.eventually_lt_const hW).exists
  let p:=(multiples n).1;let q:=(multiples n).2
  let x:ℝ:=(3*q:ℕ)*b;let y:ℝ:=(2*p:ℕ)*h
  have gap:y-x=2*h*r^n:=by
    unfold x y;push_cast;rw [show 3*(q:ℝ)*b=(q:ℝ)*(3*b) by ring,rel]
    rw [←packet_relation];unfold p q;ring
  refine ⟨x,y,gap ▸ mul_pos (mul_pos (by norm_num) hh) (pow_pos hp n),gap ▸ hn.le,?_⟩
  intro k hk
  exact ⟨(color_pair_returns (a:=2) (by decide) hk hu).multiple (3*q),(color_pair_returns (a:=1) (by decide) (by omega) hu).multiple (2*p)⟩

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.arbitrary_packet_spacing
