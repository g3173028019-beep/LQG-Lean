import LQG.Canonical.ChildResolventBounds
/-! Four separated REAL eigenvalues of the actual parent-generated
compression (one per interval cut out by the three child energies).
At each off-pole root the eigenvector has nonzero old component.
No statement about further-loop sectors or a continuum spectrum. -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Matrix Finset Set
open LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
private theorem cross {f:ℝ→ℝ} (h:Continuous f) {a b:ℝ} (hab:a<b)
    (sign:(f a<0 ∧ 0<f b) ∨ (0<f a ∧ f b<0)):
    ∃x,a<x ∧ x<b ∧ f x=0:=by
  have er:∃x∈Set.Icc a b,f x=0:=by
    rcases sign with ⟨u,v⟩|⟨u,v⟩
    · exact intermediate_value_Icc hab.le h.continuousOn ⟨u.le,v.le⟩
    · exact intermediate_value_Icc' hab.le h.continuousOn ⟨v.le,u.le⟩
  obtain ⟨x,hx,eq⟩:=er
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,eq⟩
  · rintro rfl;rcases sign with hh|hh <;>linarith
  · rintro rfl;rcases sign with hh|hh <;>linarith
theorem four_roots (p:InputData) (hg:p.κ₁≠0) (hc:0<p.c₆) (hL:0<p.κ₆):
    ∃x:Fin 4→ℝ,(x 0<p.pole 2 ∧ p.pole 2<x 1 ∧ x 1<p.pole 1 ∧
      p.pole 1<x 2 ∧ x 2<p.pole 0 ∧ p.pole 0<x 3) ∧
      (∀i k,x i≠p.pole k) ∧ ∀i,p.secular (x i)=0:=by
  obtain ⟨ha,hb⟩:=pole_order p hc hL
  obtain ⟨h2,h1,h0⟩:=anchors p hg ha hb
  obtain ⟨extm,ml,mr⟩:=far p hg
  have h:=continuous_quartic p
  obtain ⟨a,_,au,az⟩:=cross h (extm 2).1 (Or.inr ⟨ml,h2⟩)
  obtain ⟨b,bl,bu,bz⟩:=cross h ha (Or.inl ⟨h2,h1⟩)
  obtain ⟨c,cl,cu,cz⟩:=cross h hb (Or.inr ⟨h1,h0⟩)
  obtain ⟨d,dl,_,dz⟩:=cross h (extm 0).2 (Or.inl ⟨h0,mr⟩)
  let x:Fin 4→ℝ:=![a,b,c,d]
  have off(i:Fin 4)(k:Fin 3):x i≠p.pole k:=by fin_cases i <;>fin_cases k <;>dsimp [x] <;>linarith
  have root(i:Fin 4):p.quartic (x i)=0:=by fin_cases i <;>first |exact az|exact bz|exact cz|exact dz
  refine ⟨x,⟨au,bl,bu,cl,cu,dl⟩,off,fun i=>?_⟩
  have rr:=root i;rw [p.remove_poles _ (off i)] at rr
  exact (mul_eq_zero.mp rr).resolve_left (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (off i 0))
    (sub_ne_zero.mpr (off i 1))) (sub_ne_zero.mpr (off i 2)))
theorem separated_spectrum (p:InputData) (hg:p.κ₁≠0) (hc:0<p.c₆) (hL:0<p.κ₆)
    (w:B→ℂ) (hw:gauss leg w) (hn:w≠0):
    ∃x:Fin 4→ℝ,StrictMono x ∧ (∀i,p.eigenstate (x i) w≠0) ∧
      ∀i,p.matrix*ᵥp.eigenstate (x i) w=(x i:ℂ) •p.eigenstate (x i) w:=by
  obtain ⟨x,⟨q0,q1,q2,q3,q4,q5⟩,off,roots⟩:=four_roots p hg hc hL
  refine ⟨x,?_,fun i=>p.state_nonzero _ _ hn,fun i=>p.secular_state _ (off i) (roots i) _ hw⟩
  exact Fin.strictMono_iff_lt_succ.mpr (fun i=>by fin_cases i <;>dsimp <;>linarith)
theorem at_most_one (p:InputData) (hg:p.κ₁≠0) {x y:ℝ} (hx:p.secular x=0) (hy:p.secular y=0)
    (same:∀k,0<(x-p.pole k)*(y-p.pole k)):x=y:=by
  have inc(a b:ℝ)(lt:a<b)(h:∀k,0<(a-p.pole k)*(b-p.pole k)):p.secular a<p.secular b:=by
    have hh(k:Fin 3):p.weight k/(b-p.pole k)<p.weight k/(a-p.pole k):=by
      have ne:=ne_of_gt (h k);have na:=left_ne_zero_of_mul ne;have nb:=right_ne_zero_of_mul ne
      have d:p.weight k/(a-p.pole k)-p.weight k/(b-p.pole k)=
        p.weight k*(b-a)/((a-p.pole k)*(b-p.pole k)):=by field_simp;ring
      linarith only [d,div_pos (mul_pos (weight_pos p hg k) (sub_pos.mpr lt)) (h k)]
    have s:=sum_le_sum (fun k (_:k∈(univ:Finset (Fin 3)))=>(hh k).le)
    unfold secular;linarith only [lt,s]
  rcases lt_trichotomy x y with lt|eq|gt
  · linarith only [inc x y lt same,hx,hy]
  · exact eq
  · have rev(k:Fin 3):0<(y-p.pole k)*(x-p.pole k):=by rw [mul_comm];exact same k
    linarith only [inc y x gt rev,hx,hy]
#print axioms four_roots
#print axioms separated_spectrum
#print axioms at_most_one
end
end LQG.Canonical.ChildOpen.InputData
