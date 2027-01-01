import Collatz.Community.Ledger.Lower16OwnerMiddlePrice
namespace CollatzConjecture.Lower16OwnerFootRegular1
open Lower16OwnerOldPaid (Cell d)
open Lower16OwnerOldPaid (Purchases buy)
open NativeProfileFlow (companion)
open Lower16OwnerMiddlePrice (fits)
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
def cell18 : Cell:=⟨3874739,14348907,3546263286316951858,13132496513412366336,29,54,2^65⟩
theorem purchase18 : Purchases cell18 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(3546263286316951858+13132496513412366336*t)
  apply fits (by change (3546263286316951858+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell18];omega
  · exact companion .of729_79 9 (by decide +kernel) 3546263286316951858 13132496513412366336 (by decide +kernel) t
def cell19 : Cell:=⟨6709091,14348907,6140336671682357554,13132496513412366336,29,54,2^65⟩
theorem purchase19 : Purchases cell19 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(6140336671682357554+13132496513412366336*t)
  apply fits (by change (6140336671682357554+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell19];omega
  · exact companion .of729_610 6 (by decide +kernel) 6140336671682357554 13132496513412366336 (by decide +kernel) t
def cell20 : Cell:=⟨8480561,14348907,7761632537535736114,13132496513412366336,29,54,2^65⟩
theorem purchase20 : Purchases cell20 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(7761632537535736114+13132496513412366336*t)
  apply fits (by change (7761632537535736114+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell20];omega
  · exact companion .of729_304 1 (by decide +kernel) 7761632537535736114 13132496513412366336 (by decide +kernel) t
def cell21 : Cell:=⟨11129814,14348907,10186298457082587442,13132496513412366336,29,54,2^65⟩
theorem purchase21 : Purchases cell21 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(10186298457082587442+13132496513412366336*t)
  apply fits (by change (10186298457082587442+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell21];omega
  · exact companion .of729_79 9 (by decide +kernel) 10186298457082587442 13132496513412366336 (by decide +kernel) t
def cell22 : Cell:=⟨11524878,14348907,7910903553707764018,9849372385059274752,29,52,2^65⟩
theorem purchase22 : Purchases cell22 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(7910903553707764018+9849372385059274752*t)
  apply fits (by change (7910903553707764018+9849372385059274752*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell22];omega
  · exact companion .of2187_2059 4 (by decide +kernel) 7910903553707764018 9849372385059274752 (by decide +kernel) t
def cell23 : Cell:=⟨13180431,14348907,24126153976433977138,26264993026824732672,29,55,2^65⟩
theorem purchase23 : Purchases cell23 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(24126153976433977138+26264993026824732672*t)
  apply fits (by change (24126153976433977138+26264993026824732672*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell23];omega
  · exact companion .of59049_33714 1 (by decide +kernel) 24126153976433977138 26264993026824732672 (by decide +kernel) t
def cell24 : Cell:=⟨13884291,14348907,25414536289585833010,26264993026824732672,29,55,2^65⟩
theorem purchase24 : Purchases cell24 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(25414536289585833010+26264993026824732672*t)
  apply fits (by change (25414536289585833010+26264993026824732672*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell24];omega
  · exact companion .of729_481 2 (by decide +kernel) 25414536289585833010 26264993026824732672 (by decide +kernel) t
def cell25 : Cell:=⟨13964166,14348907,12780371842447993138,13132496513412366336,29,54,2^65⟩
theorem purchase25 : Purchases cell25 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(12780371842447993138+13132496513412366336*t)
  apply fits (by change (12780371842447993138+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell25];omega
  · exact companion .of729_610 6 (by decide +kernel) 12780371842447993138 13132496513412366336 (by decide +kernel) t
def cell26 : Cell:=⟨2876187,43046721,5264724544443053362,78794979080474198016,29,55,2^65⟩
theorem purchase26 : Purchases cell26 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(5264724544443053362+78794979080474198016*t)
  apply fits (by change (5264724544443053362+78794979080474198016*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell26];omega
  · exact companion .of729_93 8 (by decide +kernel) 5264724544443053362 78794979080474198016 (by decide +kernel) t
def cell27 : Cell:=⟨4019283,43046721,2758915313318515762,29548117155177824256,29,52,2^65⟩
theorem purchase27 : Purchases cell27 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(2758915313318515762+29548117155177824256*t)
  apply fits (by change (2758915313318515762+29548117155177824256*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell27];omega
  · exact companion .of243_116 3 (by decide +kernel) 2758915313318515762 29548117155177824256 (by decide +kernel) t
def cell28 : Cell:=⟨5912676,43046721,10822873496905425970,78794979080474198016,29,55,2^65⟩
theorem purchase28 : Purchases cell28 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(10822873496905425970+78794979080474198016*t)
  apply fits (by change (10822873496905425970+78794979080474198016*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell28];omega
  · exact companion .of2187_805 2 (by decide +kernel) 10822873496905425970 78794979080474198016 (by decide +kernel) t
def cell29 : Cell:=⟨6320352,43046721,8676828794889980722,59096234310355648512,29,53,2^65⟩
theorem purchase29 : Purchases cell29 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(8676828794889980722+59096234310355648512*t)
  apply fits (by change (8676828794889980722+59096234310355648512*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell29];omega
  · exact companion .of243_213 24 (by decide +kernel) 8676828794889980722 59096234310355648512 (by decide +kernel) t
def cell30 : Cell:=⟨10098333,43046721,18484519914829810738,78794979080474198016,29,55,2^65⟩
theorem purchase30 : Purchases cell30 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(18484519914829810738+78794979080474198016*t)
  apply fits (by change (18484519914829810738+78794979080474198016*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell30];omega
  · exact companion .of6561_4797 5 (by decide +kernel) 18484519914829810738 78794979080474198016 (by decide +kernel) t
def cell31 : Cell:=⟨11484108,43046721,10510557630253263154,39397489540237099008,29,54,2^65⟩
theorem purchase31 : Purchases cell31 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(10510557630253263154+39397489540237099008*t)
  apply fits (by change (10510557630253263154+39397489540237099008*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell31];omega
  · exact companion .of2187_2059 4 (by decide +kernel) 10510557630253263154 39397489540237099008 (by decide +kernel) t
def cell32 : Cell:=⟨17225094,43046721,31529717571267786034,78794979080474198016,29,55,2^65⟩
theorem purchase32 : Purchases cell32 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(31529717571267786034+78794979080474198016*t)
  apply fits (by change (31529717571267786034+78794979080474198016*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell32];omega
  · exact companion .of729_336 8 (by decide +kernel) 31529717571267786034 78794979080474198016 (by decide +kernel) t
def cell33 : Cell:=⟨17488128,43046721,48016783230479347762,118192468620711297024,29,54,2^65⟩
theorem purchase33 : Purchases cell33 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(48016783230479347762+118192468620711297024*t)
  apply fits (by change (48016783230479347762+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell33];omega
  · exact companion .of729_557 8 (by decide +kernel) 48016783230479347762 118192468620711297024 (by decide +kernel) t
def cell34 : Cell:=⟨19318647,43046721,53042800414624821298,118192468620711297024,29,54,2^65⟩
theorem purchase34 : Purchases cell34 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(53042800414624821298+118192468620711297024*t)
  apply fits (by change (53042800414624821298+118192468620711297024*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell34];omega
  · exact companion .of729_241 9 (by decide +kernel) 53042800414624821298 118192468620711297024 (by decide +kernel) t
def cell35 : Cell:=⟨25276923,43046721,17350578105998922802,29548117155177824256,29,52,2^65⟩
theorem purchase35 : Purchases cell35 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(17350578105998922802+29548117155177824256*t)
  apply fits (by change (17350578105998922802+29548117155177824256*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell35];omega
  · exact companion .of243_212 9 (by decide +kernel) 17350578105998922802 29548117155177824256 (by decide +kernel) t
#print axioms purchase18
end CollatzConjecture.Lower16OwnerFootRegular1
