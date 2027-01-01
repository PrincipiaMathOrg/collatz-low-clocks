import Collatz.Community.Ledger.Lower16OwnerMiddlePrice
namespace CollatzConjecture.Lower16OwnerFootRegular2
open Lower16OwnerOldPaid (Cell d)
open Lower16OwnerOldPaid (Purchases buy)
open NativeProfileFlow (companion)
open Lower16OwnerMiddlePrice (fits)
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
def cell36 : Cell:=⟨30059892,43046721,20633702234352014386,29548117155177824256,29,52,2^65⟩
theorem purchase36 : Purchases cell36 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(20633702234352014386+29548117155177824256*t)
  apply fits (by change (20633702234352014386+29548117155177824256*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell36];omega
  · exact companion .of243_185 4 (by decide +kernel) 20633702234352014386 29548117155177824256 (by decide +kernel) t
def cell37 : Cell:=⟨31574001,43046721,57794710598092518706,78794979080474198016,29,55,2^65⟩
theorem purchase37 : Purchases cell37 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(57794710598092518706+78794979080474198016*t)
  apply fits (by change (57794710598092518706+78794979080474198016*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell37];omega
  · exact companion .of729_579 8 (by decide +kernel) 57794710598092518706 78794979080474198016 (by decide +kernel) t
def cell38 : Cell:=⟨31837035,43046721,87414272770716446770,118192468620711297024,29,54,2^65⟩
theorem purchase38 : Purchases cell38 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(87414272770716446770+118192468620711297024*t)
  apply fits (by change (87414272770716446770+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell38];omega
  · exact companion .of729_314 2 (by decide +kernel) 87414272770716446770 118192468620711297024 (by decide +kernel) t
def cell39 : Cell:=⟨31842783,43046721,14571675822062264626,19698744770118549504,29,53,2^65⟩
theorem purchase39 : Purchases cell39 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(14571675822062264626+19698744770118549504*t)
  apply fits (by change (14571675822062264626+19698744770118549504*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell39];omega
  · exact companion .of243_24 14 (by decide +kernel) 14571675822062264626 19698744770118549504 (by decide +kernel) t
def cell40 : Cell:=⟨32926847,43046721,30135515486312360242,39397489540237099008,29,54,2^65⟩
theorem purchase40 : Purchases cell40 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(30135515486312360242+39397489540237099008*t)
  apply fits (by change (30135515486312360242+39397489540237099008*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell40];omega
  · exact companion .of2187_2059 4 (by decide +kernel) 30135515486312360242 39397489540237099008 (by decide +kernel) t
def cell41 : Cell:=⟨32991177,43046721,60388783983457924402,78794979080474198016,29,55,2^65⟩
theorem purchase41 : Purchases cell41 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(60388783983457924402+78794979080474198016*t)
  apply fits (by change (60388783983457924402+78794979080474198016*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell41];omega
  · exact companion .of729_54 6 (by decide +kernel) 60388783983457924402 78794979080474198016 (by decide +kernel) t
def cell42 : Cell:=⟨39625830,43046721,27199950491058197554,29548117155177824256,29,52,2^65⟩
theorem purchase42 : Purchases cell42 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(27199950491058197554+29548117155177824256*t)
  apply fits (by change (27199950491058197554+29548117155177824256*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell42];omega
  · exact companion .of243_131 10 (by decide +kernel) 27199950491058197554 29548117155177824256 (by decide +kernel) t
def cell43 : Cell:=⟨3799629,129140163,3477520641798982450,118192468620711297024,29,54,2^65⟩
theorem purchase43 : Purchases cell43 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(3477520641798982450+118192468620711297024*t)
  apply fits (by change (3477520641798982450+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell43];omega
  · exact companion .of243_213 24 (by decide +kernel) 3477520641798982450 118192468620711297024 (by decide +kernel) t
def cell44 : Cell:=⟨22248212,129140163,15271611221223290674,88644351465533472768,29,52,2^65⟩
theorem purchase44 : Purchases cell44 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(15271611221223290674+88644351465533472768*t)
  apply fits (by change (15271611221223290674+88644351465533472768*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell44];omega
  · exact companion .of27_9 7 (by decide +kernel) 15271611221223290674 88644351465533472768 (by decide +kernel) t
def cell45 : Cell:=⟨24531282,129140163,22451673916314945586,118192468620711297024,29,54,2^65⟩
theorem purchase45 : Purchases cell45 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(22451673916314945586+118192468620711297024*t)
  apply fits (by change (22451673916314945586+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell45];omega
  · exact companion .of59049_25773 2 (by decide +kernel) 22451673916314945586 118192468620711297024 (by decide +kernel) t
def cell46 : Cell:=⟨24575298,129140163,22491958515450918706,118192468620711297024,29,54,2^65⟩
theorem purchase46 : Purchases cell46 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(22491958515450918706+118192468620711297024*t)
  apply fits (by change (22491958515450918706+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell46];omega
  · exact companion .of19683_4716 22 (by decide +kernel) 22491958515450918706 118192468620711297024 (by decide +kernel) t
def cell47 : Cell:=⟨61590216,129140163,84553475316828097330,177288702931066945536,29,53,2^65⟩
theorem purchase47 : Purchases cell47 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(84553475316828097330+177288702931066945536*t)
  apply fits (by change (84553475316828097330+177288702931066945536*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell47];omega
  · exact companion .of729_615 11 (by decide +kernel) 84553475316828097330 177288702931066945536 (by decide +kernel) t
def cell48 : Cell:=⟨87756438,129140163,240950991267031396402,354577405862133891072,29,54,2^65⟩
theorem purchase48 : Purchases cell48 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(240950991267031396402+354577405862133891072*t)
  apply fits (by change (240950991267031396402+354577405862133891072*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell48];omega
  · exact companion .of2187_2019 15 (by decide +kernel) 240950991267031396402 354577405862133891072 (by decide +kernel) t
def cell49 : Cell:=⟨106231260,129140163,145838459046085806898,177288702931066945536,29,53,2^65⟩
theorem purchase49 : Purchases cell49 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(145838459046085806898+177288702931066945536*t)
  apply fits (by change (145838459046085806898+177288702931066945536*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell49];omega
  · exact companion .of729_435 11 (by decide +kernel) 145838459046085806898 177288702931066945536 (by decide +kernel) t
def cell50 : Cell:=⟨110624724,129140163,101246652996789143602,118192468620711297024,29,54,2^65⟩
theorem purchase50 : Purchases cell50 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(101246652996789143602+118192468620711297024*t)
  apply fits (by change (101246652996789143602+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell50];omega
  · exact companion .of59049_6090 2 (by decide +kernel) 101246652996789143602 118192468620711297024 (by decide +kernel) t
def cell51 : Cell:=⟨120066111,129140163,82415743744705200946,88644351465533472768,29,52,2^65⟩
theorem purchase51 : Purchases cell51 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(82415743744705200946+88644351465533472768*t)
  apply fits (by change (82415743744705200946+88644351465533472768*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell51];omega
  · exact companion .of243_84 2 (by decide +kernel) 82415743744705200946 88644351465533472768 (by decide +kernel) t
def cell52 : Cell:=⟨124973631,129140163,114379149510201509938,118192468620711297024,29,54,2^65⟩
theorem purchase52 : Purchases cell52 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(114379149510201509938+118192468620711297024*t)
  apply fits (by change (114379149510201509938+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell52];omega
  · exact companion .of59049_52017 2 (by decide +kernel) 114379149510201509938 118192468620711297024 (by decide +kernel) t
def cell53 : Cell:=⟨20261583,387420489,37087866523730158642,709154811724267782144,29,55,2^65⟩
theorem purchase53 : Purchases cell53 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(37087866523730158642+709154811724267782144*t)
  apply fits (by change (37087866523730158642+709154811724267782144*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell53];omega
  · exact companion .of19683_12469 3 (by decide +kernel) 37087866523730158642 709154811724267782144 (by decide +kernel) t
#print axioms purchase36
end CollatzConjecture.Lower16OwnerFootRegular2
