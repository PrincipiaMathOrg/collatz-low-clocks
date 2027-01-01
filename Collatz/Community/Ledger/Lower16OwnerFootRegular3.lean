import Collatz.Community.Ledger.Lower16OwnerMiddlePrice
namespace CollatzConjecture.Lower16OwnerFootRegular3
open Lower16OwnerOldPaid (Cell d)
open Lower16OwnerOldPaid (Purchases buy)
open NativeProfileFlow (companion)
open Lower16OwnerMiddlePrice (fits)
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
def cell54 : Cell:=⟨24525828,387420489,22446682272283511602,354577405862133891072,29,54,2^65⟩
theorem purchase54 : Purchases cell54 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(22446682272283511602+354577405862133891072*t)
  apply fits (by change (22446682272283511602+354577405862133891072*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell54];omega
  · exact companion .of729_435 11 (by decide +kernel) 22446682272283511602 354577405862133891072 (by decide +kernel) t
def cell55 : Cell:=⟨60604992,387420489,55467280666072875826,354577405862133891072,29,54,2^65⟩
theorem purchase55 : Purchases cell55 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(55467280666072875826+354577405862133891072*t)
  apply fits (by change (55467280666072875826+354577405862133891072*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell55];omega
  · exact companion .of243_84 2 (by decide +kernel) 55467280666072875826 354577405862133891072 (by decide +kernel) t
def cell56 : Cell:=⟨68334861,387420489,31270929887273368114,177288702931066945536,29,53,2^65⟩
theorem purchase56 : Purchases cell56 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(31270929887273368114+177288702931066945536*t)
  apply fits (by change (31270929887273368114+177288702931066945536*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell56];omega
  · exact companion .of6561_3174 7 (by decide +kernel) 31270929887273368114 177288702931066945536 (by decide +kernel) t
def cell57 : Cell:=⟨84096690,387420489,76967499608124438322,354577405862133891072,29,54,2^65⟩
theorem purchase57 : Purchases cell57 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(76967499608124438322+354577405862133891072*t)
  apply fits (by change (76967499608124438322+354577405862133891072*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell57];omega
  · exact companion .of27_9 7 (by decide +kernel) 76967499608124438322 354577405862133891072 (by decide +kernel) t
def cell58 : Cell:=⟨90054213,387420489,164839962225079302706,709154811724267782144,29,55,2^65⟩
theorem purchase58 : Purchases cell58 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(164839962225079302706+709154811724267782144*t)
  apply fits (by change (164839962225079302706+709154811724267782144*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell58];omega
  · exact companion .of6561_3174 7 (by decide +kernel) 164839962225079302706 709154811724267782144 (by decide +kernel) t
def cell59 : Cell:=⟨149401746,387420489,273472803765152752690,709154811724267782144,29,55,2^65⟩
theorem purchase59 : Purchases cell59 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(273472803765152752690+709154811724267782144*t)
  apply fits (by change (273472803765152752690+709154811724267782144*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell59];omega
  · exact companion .of19683_19030 3 (by decide +kernel) 273472803765152752690 709154811724267782144 (by decide +kernel) t
def cell60 : Cell:=⟨199246698,387420489,91177905483634401586,177288702931066945536,29,53,2^65⟩
theorem purchase60 : Purchases cell60 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(91177905483634401586+177288702931066945536*t)
  apply fits (by change (91177905483634401586+177288702931066945536*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell60];omega
  · exact companion .of2187_375 20 (by decide +kernel) 91177905483634401586 177288702931066945536 (by decide +kernel) t
def cell61 : Cell:=⟨278541909,387420489,509857741006575346738,709154811724267782144,29,55,2^65⟩
theorem purchase61 : Purchases cell61 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(509857741006575346738+709154811724267782144*t)
  apply fits (by change (509857741006575346738+709154811724267782144*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell61];omega
  · exact companion .of19683_5908 3 (by decide +kernel) 509857741006575346738 709154811724267782144 (by decide +kernel) t
def cell62 : Cell:=⟨344984751,387420489,315739104405159693106,354577405862133891072,29,54,2^65⟩
theorem purchase62 : Purchases cell62 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(315739104405159693106+354577405862133891072*t)
  apply fits (by change (315739104405159693106+354577405862133891072*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell62];omega
  · exact companion .of729_615 11 (by decide +kernel) 315739104405159693106 354577405862133891072 (by decide +kernel) t
#print axioms purchase54
end CollatzConjecture.Lower16OwnerFootRegular3
