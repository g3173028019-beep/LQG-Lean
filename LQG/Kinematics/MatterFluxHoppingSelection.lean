import LQG.Kinematics.MatterFluxCasimirJet
/-! The nonzero spin-Casimir/area projector on the entire N=2 open-link
sector is the singly separated occupation, as read independently by
the finite central pulse and the three Weyl central differences.
The kinetic transport does not commute with it; the exact kernel of
their commutator is one exchange-odd dark state. In particular after
the endpoint half-turn projection no nonzero vector can be a common
eigenvector. Equalities refer to the specified finite hopping block. -/
namespace LQG.Kinematics.Matter.Fock
universe u
variable {K:Type u} [Lean.Grind.Field K] (s:Scalars K)
def difference (a b:Coeff K):Coeff K:=⟨a.left-b.left,a.separated-b.separated,a.right-b.right⟩
def zero:Coeff K:=⟨0,0,0⟩
theorem cut_readout (c:Coeff K):difference c (pulse c)=scale 2 (occupied c):=by
  apply Coeff.ext <;> dsimp [difference,pulse,occupied,scale] <;> grind
theorem projector (c:Coeff K):occupied (occupied c)=occupied c:=rfl
def bracket (t u v:K) (c:Coeff K):Coeff K:=
  difference (occupied (ham t u v c)) (ham t u v (occupied c))
theorem measured_bracket (t u v:K) (c:Coeff K):bracket t u v c=
    ⟨-2*t*c.separated,t*(c.left+c.right),-2*t*c.separated⟩:=by
  apply Coeff.ext <;> dsimp [bracket,difference,occupied,ham,effective] <;> grind
include s in
theorem dark_iff (t u v:K) (nt:t≠0) (c:Coeff K):
    bracket t u v c=zero ↔ c=scale c.left dark:=by
  rw [measured_bracket];constructor
  · intro e;have h:=congrArg Coeff.left e;have m:=congrArg Coeff.separated e;dsimp [zero] at h m
    have inv:=Lean.Grind.Field.mul_inv_cancel nt
    have vanish:c.separated=0:=s.twice _ (by grind)
    apply Coeff.ext <;> dsimp [dark,scale] <;> grind
  · intro e
    have h:=congrArg Coeff.separated e;have r:=congrArg Coeff.right e
    dsimp [dark,scale] at h r;apply Coeff.ext <;> dsimp [zero] <;> grind
include s in
theorem no_even_kernel (t u v:K) (nt:t≠0) (c:Coeff K) (even:swapCoeff c=c)
    (vanish:bracket t u v c=zero):c=zero:=by
  have d:=(dark_iff s t u v nt c).mp vanish
  have h:=congrArg Coeff.left even;have z:=congrArg Coeff.right d;have q:=congrArg Coeff.separated d
  dsimp [dark,swapCoeff,scale] at h z q
  have l:=s.twice c.left (by grind)
  apply Coeff.ext <;> dsimp [zero] <;> grind
theorem common_annihilated (t u v k e:K) (c:Coeff K)
    (ha:occupied c=scale k c) (he:ham t u v c=scale e c):bracket t u v c=zero:=by
  have first:occupied (scale e c)=scale e (occupied c):=by apply Coeff.ext <;> dsimp [occupied,scale] <;> grind
  have second:ham t u v (scale k c)=scale k (ham t u v c):=by apply Coeff.ext <;> dsimp [ham,effective,scale] <;> grind
  unfold bracket;rw [he,first,ha,second,he]
  apply Coeff.ext <;> dsimp [difference,scale,zero] <;> grind
include s in
theorem incompatible_after_exchange (t u v:K) (nt:t≠0) (c:Coeff K)
    (even:swapCoeff c=c) (nontriv:nonzero c):¬∃k e:K,occupied c=scale k c ∧ ham t u v c=scale e c:=by
  rintro ⟨k,e,ha,he⟩
  have z:=no_even_kernel s _ _ _ nt c even (common_annihilated _ _ _ k e c ha he)
  rw [z] at nontriv;exact nontriv ⟨rfl,rfl,rfl⟩
#print axioms cut_readout
#print axioms dark_iff
#print axioms incompatible_after_exchange
end LQG.Kinematics.Matter.Fock
