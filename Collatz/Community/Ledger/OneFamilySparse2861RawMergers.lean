import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

namespace CollatzConjecture.OneFamilySparse2861RawMergers
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open private replay result move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Cell where
  residue : ℕ
  period : ℕ
  lowerClock : ℕ
  upperClock : ℕ
  first : ℕ
  stride : ℕ
deriving DecidableEq

def catalogue : List Cell := [
  ⟨1648824,8388608,27,27,313373,1594323⟩,
  ⟨2304184,16777216,28,28,656894,4782969⟩,
  ⟨3418296,16777216,28,28,974513,4782969⟩,
  ⟨198840,33554432,29,29,85031,14348907⟩,
  ⟨2107576,33554432,29,29,300422,4782969⟩,
  ⟨5179576,33554432,29,29,2214947,14348907⟩,
  ⟨7612600,33554432,29,29,3255383,14348907⟩,
  ⟨11086008,33554432,29,29,1580240,4782969⟩,
  ⟨12134584,33554432,29,29,5189123,14348907⟩,
  ⟨14960824,33554432,29,29,2132570,4782969⟩,
  ⟨17770680,33554432,29,29,2533097,4782969⟩,
  ⟨23275704,33554432,29,29,9953408,14348907⟩,
  ⟨9709752,67108864,30,30,2076095,14348907⟩,
  ⟨14166200,67108864,30,30,3028952,14348907⟩,
  ⟨19204280,67108864,30,30,4106171,14348907⟩,
  ⟨25364664,67108864,30,30,16270067,43046721⟩,
  ⟨26159288,67108864,30,30,5593259,14348907⟩,
  ⟨26847416,67108864,30,30,5740391,14348907⟩,
  ⟨30345400,67108864,30,30,19464941,43046721⟩,
  ⟨32778424,67108864,30,30,21025595,43046721⟩,
  ⟨37300408,67108864,30,30,23926205,43046721⟩,
  ⟨44050616,67108864,30,30,9418700,14348907⟩,
  ⟨53029048,67108864,30,30,11338427,14348907⟩,
  ⟨54986936,67108864,30,30,11757053,14348907⟩,
  ⟨56903864,67108864,30,30,12166922,14348907⟩,
  ⟨63383736,67108864,30,30,13552418,14348907⟩,
  ⟨27273400,134217728,31,31,8747210,43046721⟩,
  ⟨30353592,134217728,31,31,3245033,14348907⟩,
  ⟨42141880,134217728,31,31,40547621,129140163⟩,
  ⟨43976888,134217728,31,31,14104403,43046721⟩,
  ⟨47065272,134217728,31,31,15094919,43046721⟩,
  ⟨47122616,134217728,31,31,45339932,129140163⟩,
  ⟨49555640,134217728,31,31,47680913,129140163⟩,
  ⟨54077624,134217728,31,31,52031828,129140163⟩,
  ⟨60041400,134217728,31,31,19256663,43046721⟩,
  ⟨75901112,134217728,31,31,24343238,43046721⟩,
  ⟨76490936,134217728,31,31,24532409,43046721⟩,
  ⟨76556472,134217728,31,31,8184476,14348907⟩,
  ⟨86051000,134217728,31,31,9199514,14348907⟩,
  ⟨103360696,134217728,31,31,33150161,43046721⟩,
  ⟨105318584,134217728,31,31,33778100,43046721⟩,
  ⟨106047672,134217728,31,31,34011935,43046721⟩,
  ⟨125774008,134217728,31,31,13446209,14348907⟩,
  ⟨128207032,134217728,31,31,13706318,14348907⟩,
  ⟨131606712,134217728,31,31,42209309,43046721⟩]

private def valid (c : Cell) : Bool :=
  let b:=10+144*c.residue
  let d:=144*c.period
  decide (replay c.lowerClock b d=some (c.first,c.stride) ∧
    replay c.upperClock (9*b-1) (9*d)=some (c.first,c.stride))

private theorem checked : catalogue.all valid=true := by decide +kernel

/-- Each of these forty-five whole raw binary classes satisfies the original Sparse comparison. -/
theorem original (c : Cell) (mem : c ∈ catalogue) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Q P (10+144*(c.residue+c.period*j)) := by
  have ok := List.all_eq_true.mp checked c mem
  simp only [valid, decide_eq_true_eq] at ok
  let b:=10+144*c.residue
  let d:=144*c.period
  have one := result c.lowerClock b d c.first c.stride j ok.1
  have two := result c.upperClock (9*b-1) (9*d) c.first c.stride j ok.2
  change P (10+144*(c.residue+c.period*j)) ↔ P (9*(10+144*(c.residue+c.period*j))-1)
  rw [show 10+144*(c.residue+c.period*j)=b+d*j by dsimp [b,d];ring]
  have pos : 0<b := by dsimp [b];omega
  rw [show 9*(b+d*j)-1=(9*b-1)+9*d*j by rw [Nat.mul_add,Nat.mul_assoc 9 d j];omega]
  exact move inv (one.trans two.symm)

theorem first (j : ℕ) {P : ℕ→Prop} (inv : ∀ z,P z ↔ P (shortcutStep z)) :
    Q P (10+144*(1648824+8388608*j)) :=
  original ⟨1648824,8388608,27,27,313373,1594323⟩ (by decide +kernel) j inv

#print axioms original
#print axioms first
end CollatzConjecture.OneFamilySparse2861RawMergers
