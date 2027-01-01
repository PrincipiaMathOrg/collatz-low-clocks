import Collatz.Community.Ledger.Lower16OwnerMiddlePrice
namespace CollatzConjecture.Lower16OwnerFootRegular0
open Lower16OwnerOldPaid (Cell d)
open Lower16OwnerOldPaid (Purchases buy)
open NativeProfileFlow (companion)
open Lower16OwnerMiddlePrice (fits)
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096
def cell0 : Cell:=⟨42311,59049,116173603670102578,162129586585337856,29,54,2^65⟩
theorem purchase0 : Purchases cell0 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(116173603670102578+162129586585337856*t)
  apply fits (by change (116173603670102578+162129586585337856*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell0];omega
  · exact companion .of81_64 1 (by decide +kernel) 116173603670102578 162129586585337856 (by decide +kernel) t
def cell1 : Cell:=⟨165557,531441,454567531226819122,1459166279268040704,29,54,2^65⟩
theorem purchase1 : Purchases cell1 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(454567531226819122+1459166279268040704*t)
  apply fits (by change (454567531226819122+1459166279268040704*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell1];omega
  · exact companion .of243_43 17 (by decide +kernel) 454567531226819122 1459166279268040704 (by decide +kernel) t
def cell2 : Cell:=⟨283655,1594323,519217802931663154,2918332558536081408,29,55,2^65⟩
theorem purchase2 : Purchases cell2 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(519217802931663154+2918332558536081408*t)
  apply fits (by change (519217802931663154+2918332558536081408*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell2];omega
  · exact companion .of729_637 4 (by decide +kernel) 519217802931663154 2918332558536081408 (by decide +kernel) t
def cell3 : Cell:=⟨900747,1594323,927436168985209138,1641562064176545792,29,51,2^65⟩
theorem purchase3 : Purchases cell3 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(927436168985209138+1641562064176545792*t)
  apply fits (by change (927436168985209138+1641562064176545792*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell3];omega
  · exact companion .of729_304 1 (by decide +kernel) 927436168985209138 1641562064176545792 (by decide +kernel) t
def cell4 : Cell:=⟨920430,1594323,947702367308376370,1641562064176545792,29,51,2^65⟩
theorem purchase4 : Purchases cell4 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(947702367308376370+1641562064176545792*t)
  apply fits (by change (947702367308376370+1641562064176545792*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell4];omega
  · exact companion .of729_610 6 (by decide +kernel) 947702367308376370 1641562064176545792 (by decide +kernel) t
def cell5 : Cell:=⟨1589652,1594323,1636753110296062258,1641562064176545792,29,51,2^65⟩
theorem purchase5 : Purchases cell5 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1636753110296062258+1641562064176545792*t)
  apply fits (by change (1636753110296062258+1641562064176545792*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell5];omega
  · exact companion .of729_79 9 (by decide +kernel) 1636753110296062258 1641562064176545792 (by decide +kernel) t
def cell6 : Cell:=⟨482715,4782969,331345380843219250,3283124128353091584,29,52,2^65⟩
theorem purchase6 : Purchases cell6 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(331345380843219250+3283124128353091584*t)
  apply fits (by change (331345380843219250+3283124128353091584*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell6];omega
  · exact companion .of729_610 6 (by decide +kernel) 331345380843219250 3283124128353091584 (by decide +kernel) t
def cell7 : Cell:=⟨1367505,4782969,312894221308413490,1094374709451030528,29,52,2^65⟩
theorem purchase7 : Purchases cell7 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(312894221308413490+1094374709451030528*t)
  apply fits (by change (312894221308413490+1094374709451030528*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell7];omega
  · exact companion .of729_336 10 (by decide +kernel) 312894221308413490 1094374709451030528 (by decide +kernel) t
def cell8 : Cell:=⟨1486548,4782969,1020396123830905138,3283124128353091584,29,52,2^65⟩
theorem purchase8 : Purchases cell8 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1020396123830905138+3283124128353091584*t)
  apply fits (by change (1020396123830905138+3283124128353091584*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell8];omega
  · exact companion .of729_79 9 (by decide +kernel) 1020396123830905138 3283124128353091584 (by decide +kernel) t
def cell9 : Cell:=⟨1539225,4782969,1056554654172468274,3283124128353091584,29,52,2^65⟩
theorem purchase9 : Purchases cell9 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1056554654172468274+3283124128353091584*t)
  apply fits (by change (1056554654172468274+3283124128353091584*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell9];omega
  · exact companion .of27_13 16 (by decide +kernel) 1056554654172468274 3283124128353091584 (by decide +kernel) t
def cell10 : Cell:=⟨1758810,4782969,4829128492730812210,13132496513412366336,29,54,2^65⟩
theorem purchase10 : Purchases cell10 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(4829128492730812210+13132496513412366336*t)
  apply fits (by change (4829128492730812210+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell10];omega
  · exact companion .of59049_33714 1 (by decide +kernel) 4829128492730812210 13132496513412366336 (by decide +kernel) t
def cell11 : Cell:=⟨1904580,4782969,1961012283466737970,4924686192529637376,29,51,2^65⟩
theorem purchase11 : Purchases cell11 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1961012283466737970+4924686192529637376*t)
  apply fits (by change (1961012283466737970+4924686192529637376*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell11];omega
  · exact companion .of2187_2059 4 (by decide +kernel) 1961012283466737970 4924686192529637376 (by decide +kernel) t
def cell12 : Cell:=⟨2844675,4782969,1952641246696597810,3283124128353091584,29,52,2^65⟩
theorem purchase12 : Purchases cell12 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1952641246696597810+3283124128353091584*t)
  apply fits (by change (1952641246696597810+3283124128353091584*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell12];omega
  · exact companion .of729_304 1 (by decide +kernel) 1952641246696597810 3283124128353091584 (by decide +kernel) t
def cell13 : Cell:=⟨2961828,4782969,677685791125423666,1094374709451030528,29,52,2^65⟩
theorem purchase13 : Purchases cell13 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(677685791125423666+1094374709451030528*t)
  apply fits (by change (677685791125423666+1094374709451030528*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell13];omega
  · exact companion .of729_579 10 (by decide +kernel) 677685791125423666 1094374709451030528 (by decide +kernel) t
def cell14 : Cell:=⟨3881592,4782969,10657605995665606450,13132496513412366336,29,54,2^65⟩
theorem purchase14 : Purchases cell14 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(10657605995665606450+13132496513412366336*t)
  apply fits (by change (10657605995665606450+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell14];omega
  · exact companion .of59049_33714 1 (by decide +kernel) 10657605995665606450 13132496513412366336 (by decide +kernel) t
def cell15 : Cell:=⟨4556151,4782969,1042477360942433842,1094374709451030528,29,52,2^65⟩
theorem purchase15 : Purchases cell15 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1042477360942433842+1094374709451030528*t)
  apply fits (by change (1042477360942433842+1094374709451030528*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell15];omega
  · exact companion .of729_93 10 (by decide +kernel) 1042477360942433842 1094374709451030528 (by decide +kernel) t
def cell16 : Cell:=⟨665475,14348907,1218121185433356082,26264993026824732672,29,55,2^65⟩
theorem purchase16 : Purchases cell16 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1218121185433356082+26264993026824732672*t)
  apply fits (by change (1218121185433356082+26264993026824732672*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell16];omega
  · exact companion .of59049_33714 1 (by decide +kernel) 1218121185433356082 26264993026824732672 (by decide +kernel) t
def cell17 : Cell:=⟨1386729,14348907,1269171194889005362,13132496513412366336,29,54,2^65⟩
theorem purchase17 : Purchases cell17 :=by
  apply buy _ (by decide +kernel)
  intro L t
  change _ ≤ 2^65*(1269171194889005362+13132496513412366336*t)
  apply fits (by change (1269171194889005362+13132496513412366336*t)%2304=2098;omega)
  · dsimp [Row314OwnThreeFourFive.Raised,d,cell17];omega
  · exact companion .of729_304 1 (by decide +kernel) 1269171194889005362 13132496513412366336 (by decide +kernel) t
#print axioms purchase0
end CollatzConjecture.Lower16OwnerFootRegular0
