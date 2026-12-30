import Init.Grind
/-! Two spatial Fourier momenta of a true finite curved Regge-Maxwell box.
Original independent-edge third variation. Full 90-real estimates supplied
by the external exact/directed-interval certificates. -/
namespace LQG.Continuum.ReggeElectrovacSecondHarmonic
def part0Lo : Rat := (24023294798049648869837413603031826675665949690577590700179361/1532495540865888858358347027150309183618739122183602176:Rat)
def part0Hi : Rat := (24023294798049648870027326353402437785117444554292137189170285/1532495540865888858358347027150309183618739122183602176:Rat)
def part1Lo : Rat := (77194697199379496475032019109536175080136526141847913499361119/766247770432944429179173513575154591809369561091801088:Rat)
def part1Hi : Rat := (154389394398758993110465897951736670236940994807331729101782903/1532495540865888858358347027150309183618739122183602176:Rat)
def part2Lo : Rat := (-44578659147471243135836697792345995498211995055671605465594519/383123885216472214589586756787577295904684780545900544:Rat)
def part2Hi : Rat := (-89157318294942486271673395584691941708594647146108722805210591/766247770432944429179173513575154591809369561091801088:Rat)
def measuredLo : Rat := (140600275303814029872981198511920508373674208920344552188895/766247770432944429179173513575154591809369561091801088:Rat)
def measuredHi : Rat := (281200550607628520299702497363889401444930242102189839803647/1532495540865888858358347027150309183618739122183602176:Rat)
theorem measured_strictly_positive : 18349192092/100000 < measuredLo ∧
  measuredLo<measuredHi ∧ measuredHi<18349192094/100000 := by decide +kernel
theorem cancellation_is_physical :
  part0Lo>15000000 ∧ part1Lo>100000000 ∧ part2Hi< -116000000 ∧
  part0Lo+part1Lo+part2Lo>0 ∧ part0Hi+part1Hi+part2Hi<100000 := by decide +kernel
/-- ±1 is the real fundamental; ±2 is a distinct second harmonic on Z/6.
The mixed cosine/sine source has no zero Fourier component by symmetry.
Only (++,-2) and (--,+2) survive in its pairing with the second harmonic. -/
def triples : List (Nat × Nat × Nat) :=
  ([1,5]:List Nat).flatMap fun a=>[1,5].flatMap fun b=>[2,4].map fun c=>(a,b,c)
theorem selection : triples.filter (fun t=>(t.1+t.2.1+t.2.2)%6==0)
     =[(1,1,4),(5,5,2)] := by decide +kernel
#print axioms measured_strictly_positive
#print axioms selection
end LQG.Continuum.ReggeElectrovacSecondHarmonic
