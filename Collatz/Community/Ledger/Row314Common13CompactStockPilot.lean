import Collatz.Community.Ledger.Row314Common13OriginalPriceCarry0
import Collatz.Community.Ledger.Row314Common13OriginalPriceFloor0
import Collatz.Community.Ledger.Row314Common13WalletBankCore
import Collatz.Community.Ledger.Row314Common34C10
import Collatz.Community.Ledger.Row314Common34C11
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C14
import Collatz.Community.Ledger.Row314Common34C16
import Collatz.Community.Ledger.Row314Common34C17
import Collatz.Community.Ledger.Row314Common34C18
import Collatz.Community.Ledger.Row314Common34C20
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C31
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C35
import Collatz.Community.Ledger.Row314Common34C37
import Collatz.Community.Ledger.Row314Common34C4
import Collatz.Community.Ledger.Row314Common34C41
import Collatz.Community.Ledger.Row314Common34C44
import Collatz.Community.Ledger.Row314Common34C45
import Collatz.Community.Ledger.Row314Common34C46
import Collatz.Community.Ledger.Row314Common34C49
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C51
import Collatz.Community.Ledger.Row314Common34C52
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C6
import Collatz.Community.Ledger.Row314Common34C64
import Collatz.Community.Ledger.Row314Common34C7
import Collatz.Community.Ledger.Row314Common34C70
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34C81
import Collatz.Community.Ledger.Row314Common34C89
import Collatz.Community.Ledger.Row314Common34F15
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Common34F3
import Collatz.Community.Ledger.Row314Common34F36
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry006
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry008
import Collatz.Community.Ledger.Row314Shared54Carry009
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry012
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry016
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry018
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry020
import Collatz.Community.Ledger.Row314Shared54Carry021
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Carry024
import Collatz.Community.Ledger.Row314Shared54Carry025
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor005
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor008
import Collatz.Community.Ledger.Row314Shared54Floor009
import Collatz.Community.Ledger.Row314Shared54Floor010
import Collatz.Community.Ledger.Row314Shared54Floor011
import Collatz.Community.Ledger.Row314Shared54Floor012
import Collatz.Community.Ledger.Row314Shared54Floor013
import Collatz.Community.Ledger.Row314Shared54Floor016
import Collatz.Community.Ledger.Row314Shared54Floor017
import Collatz.Community.Ledger.Row314Shared54Floor018
import Collatz.Community.Ledger.Row314Shared54Floor021
import Collatz.Community.Ledger.Row314Shared54Floor026

namespace CollatzConjecture.Row314Common13CompactStock
open Row314Common13WalletAffine (Ray Registered val)
open Row314RunOneSourceOriginal (stock)

abbrev StockEntry := {r : Ray // Registered r}

def face (a b : ℕ) (original : ∀ k, stock (a+b*k)=a+b*k) : StockEntry :=
  ⟨⟨a,b,1⟩,by intro k; simpa only [val,Nat.one_mul] using original k⟩

def marked (a b fee : ℕ) (original : ∀ k, stock (a+b*k)=fee*(a+b*k)) : StockEntry :=
  ⟨⟨a,b,fee⟩,original⟩

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
def page000 : Array StockEntry := #[
  face 290319321394 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet27,
  face 100590856498 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet14,
  face 412706098 603979776 CollatzConjecture.Row314Shared54Coupons.wallet73,
  face 14026825522 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet82,
  face 372019762 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet7,
  face 37674436402 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet3,
  face 2600556850 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet31,
  face 2949771826 4831838208 CollatzConjecture.Row314Shared54Coupons.wallet54,
  face 127701418546 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet30,
  face 1111505176882 1236950581248 CollatzConjecture.Row314Shared54Coupons.wallet104,
  face 96301573426 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet43,
  face 161613874 301989888 CollatzConjecture.Row314Shared54Coupons.wallet28,
  face 1627863346 2415919104 CollatzConjecture.Row314Shared54Coupons.wallet12,
  face 1460530 603979776 CollatzConjecture.Row314Shared54Coupons.wallet5,
  marked 73605252754 38654705664 (2^30) CollatzConjecture.Row314Shared54Coupons.carry124,
  face 5042746162 19327352832 CollatzConjecture.Row314Shared54Coupons.wallet74,
  face 294156082 603979776 CollatzConjecture.Row314Shared54Coupons.wallet216,
  face 9824523058 28991029248 CollatzConjecture.Row314Shared54Coupons.wallet324,
  face 797778226 3057647616 CollatzConjecture.Row314Shared54Coupons.wallet119,
  face 18347083570 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet38,
  face 7838621798194 8349416423424 CollatzConjecture.Row314Shared54Coupons.wallet113,
  face 269733682 301989888 CollatzConjecture.Row314Shared54Coupons.wallet24,
  marked 184553362 603979776 (2^30) CollatzConjecture.Row314Shared54Coupons.carry64,
  marked 14358211282 9663676416 (2^30) CollatzConjecture.Row314Shared54Coupons.carry310,
  marked 36541304722 77309411328 (2^30) CollatzConjecture.Row314Shared54Coupons.carry53,
  marked 85268089234 77309411328 (2^30) CollatzConjecture.Row314Shared54Coupons.carry267,
  marked 1204239250 1207959552 (2^30) CollatzConjecture.Row314Shared54Coupons.carry50,
  marked 508920850 603979776 (2^30) CollatzConjecture.Row314Shared54Coupons.carry23,
  face 3999368242 4831838208 CollatzConjecture.Row314Shared54Coupons.wallet10,
  face 16391605042 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet23,
  face 975999538 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet35,
  face 578518066 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet44,
  face 11078111026 14495514624 CollatzConjecture.Row314Shared54Coupons.wallet20,
  face 363824434 603979776 CollatzConjecture.Row314Shared54Coupons.wallet36,
  face 1414434610 14495514624 CollatzConjecture.Row314Shared54Coupons.wallet22,
  face 6246272818 14495514624 CollatzConjecture.Row314Shared54Coupons.wallet37,
  face 63657547570 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet29,
  face 454445362 603979776 CollatzConjecture.Row314Shared54Coupons.wallet0,
  face 456942477106 463856467968 CollatzConjecture.Row314Shared54Coupons.wallet64,
  face 152455474 603979776 CollatzConjecture.Row314Shared54Coupons.wallet93,
  face 198693347122 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet50,
  face 825412402 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet33,
  face 76687321906 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet47,
  face 33142546738 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet18,
  face 11485200178 19327352832 CollatzConjecture.Row314Shared54Coupons.wallet2,
  face 69384183346 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet170,
  face 28010759986 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet151,
  face 122253161266 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet57,
  face 268571787058 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet117,
  face 222758829874 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet1,
  face 278866070578 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet191,
  face 53090767666 1855425871872 CollatzConjecture.Row314Shared54Coupons.wallet149,
  face 1290041348914 1855425871872 CollatzConjecture.Row314Shared54Coupons.wallet148,
  face 1843185970 9663676416 CollatzConjecture.Row314Shared54Coupons.wallet26,
  face 1493970994 4831838208 CollatzConjecture.Row314Shared54Coupons.wallet9,
  marked 29256033682 57982058496 (2^30) CollatzConjecture.Row314Common34Coupons.carry421,
  marked 16737844114 77309411328 (2^30) CollatzConjecture.Row314Common34Coupons.carry1110,
  marked 67959305938 77309411328 (2^30) CollatzConjecture.Row314Common34Coupons.carry1122,
  face 22383350578 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet186,
  marked 71211150226 231928233984 (2^30) CollatzConjecture.Row314Common34Coupons.carry1069,
  marked 148520561554 231928233984 (2^30) CollatzConjecture.Row314Shared54Coupons.carry101,
  face 5539488300082 9895604649984 CollatzConjecture.Row314Common34Coupons.wallet739,
  marked 6531993298 9663676416 (2^30) CollatzConjecture.Row314Shared54Coupons.carry11,
  marked 7536119698 19327352832 (2^30) CollatzConjecture.Row314Shared54Coupons.carry143,
  marked 33455322514 38654705664 (2^30) CollatzConjecture.Row314Shared54Coupons.carry399,
  marked 2534644882 4831838208 (2^30) CollatzConjecture.Row314Common34Coupons.carry440,
  marked 83484000658 86973087744 (2^30) CollatzConjecture.Row314Shared54Coupons.carry472,
  marked 1011609298 2415919104 (2^30) CollatzConjecture.Row314Shared54Coupons.carry297,
  marked 420628114 254803968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry57,
  marked 149900050 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry349,
  face 674009650 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet13,
  face 4147832438578 4947802324992 CollatzConjecture.Row314Shared54Coupons.wallet41,
  face 70029874 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet49,
  face 282956534578 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet65,
  face 1306436953906 1391569403904 CollatzConjecture.Row314Shared54Coupons.wallet97,
  face 13894730290 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet40,
  face 31374254386 48922361856 CollatzConjecture.Row314Shared54Coupons.wallet102,
  face 498520882 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet8,
  face 43282019890 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet96,
  face 28965468466 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet21,
  face 264754049842 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet56,
  face 631542322 1207959552 CollatzConjecture.Row314Shared54Coupons.wallet66,
  face 50960129842 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet92,
  face 19517672242 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet25,
  face 257504875570 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet63,
  face 179519390002 463856467968 CollatzConjecture.Row314Shared54Coupons.wallet16,
  face 301291573042 618475290624 CollatzConjecture.Row314Shared54Coupons.wallet105,
  face 2320404274 28991029248 CollatzConjecture.Row314Shared54Coupons.wallet143,
  face 2137886281522 2473901162496 CollatzConjecture.Row314Shared54Coupons.wallet122,
  face 138768334642 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet107,
  face 117480674098 231928233984 CollatzConjecture.Row314Common34Coupons.wallet106,
  face 135013846834 2473901162496 CollatzConjecture.Row314Shared54Coupons.wallet98,
  face 5704726834 9663676416 CollatzConjecture.Row314Shared54Coupons.wallet331,
  face 2026081935154 3710851743744 CollatzConjecture.Row314Shared54Coupons.wallet52,
  marked 931268242 679477248 (2^30) CollatzConjecture.Row314Shared54Coupons.carry2,
  marked 121864941586 77309411328 (2^30) CollatzConjecture.Row314Shared54Coupons.carry231,
  marked 71060155282 115964116992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry195,
  marked 109714860946 115964116992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry278,
  marked 1297148626 2415919104 (2^30) CollatzConjecture.Row314Shared54Coupons.carry114,
  marked 15686273746 115964116992 (2^30) CollatzConjecture.Row314Common34Coupons.carry546,
  marked 14261709394 19327352832 (2^30) CollatzConjecture.Row314Common34Coupons.carry538,
  marked 217778194 2717908992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry239,
  marked 57517714 63700992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry296,
  marked 89976696850 154618822656 (2^30) CollatzConjecture.Row314Common34Coupons.carry1880,
  marked 158836114 226492416 (2^30) CollatzConjecture.Row314Shared54Coupons.carry285,
  marked 224162578 452984832 (2^30) CollatzConjecture.Row314Common34Coupons.carry1685,
  marked 1126647442 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry75,
  marked 2583512722 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry107,
  marked 2029717522 2717908992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry407,
  marked 1277642386 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry13,
  marked 1205039890 1207959552 (2^30) CollatzConjecture.Row314Shared54Coupons.carry87,
  marked 26566436242 57982058496 (2^30) CollatzConjecture.Row314Common34Coupons.carry762,
  marked 1100105362 764411904 (2^30) CollatzConjecture.Row314Shared54Coupons.carry9,
  marked 822095506 5435817984 (2^30) CollatzConjecture.Row314Shared54Coupons.carry147,
  marked 1505904274 764411904 (2^30) CollatzConjecture.Row314Shared54Coupons.carry159,
  marked 519768082 2717908992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry192,
  face 6233596210 27518828544 CollatzConjecture.Row314Shared54Coupons.wallet393,
  face 11669414194 27518828544 CollatzConjecture.Row314Shared54Coupons.wallet195,
  face 437068594 1019215872 CollatzConjecture.Row314Shared54Coupons.wallet410,
  face 6033134386 6115295232 CollatzConjecture.Row314Shared54Coupons.wallet409,
  marked 4289871250 3439853568 (2^30) CollatzConjecture.Row314Shared54Coupons.carry246,
  marked 27455077522 38654705664 (2^30) CollatzConjecture.Row314Shared54Coupons.carry259,
  marked 5895160210 9663676416 (2^30) CollatzConjecture.Row314Shared54Coupons.carry48,
  face 93473074 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet293,
  marked 59942683666 77309411328 (2^30) CollatzConjecture.Row314Common34Coupons.carry325,
  marked 108714930706 154618822656 (2^30) CollatzConjecture.Row314Common34Coupons.carry1186,
  marked 375157522 452984832 (2^30) CollatzConjecture.Row314Shared54Coupons.carry277,
  face 14424269503389490 15199648742375424 CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet0,
  marked 1535284882 4831838208 (2^30) CollatzConjecture.Row314Shared54Coupons.carry186,
  marked 3284811154 3439853568 (2^30) CollatzConjecture.Row314Common34Coupons.carry606,
  marked 9531049618 8153726976 (2^30) CollatzConjecture.Row314Shared54Coupons.carry464,
  marked 136959634 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry121,
  marked 82683784594 28991029248 (2^30) CollatzConjecture.Row314Shared54Coupons.carry7,
  face 4845318706 8153726976 CollatzConjecture.Row314Shared54Coupons.wallet221,
  face 55578919474 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet645,
  marked 79824317842 77309411328 (2^30) CollatzConjecture.Row314Shared54Coupons.carry80,
  face 19407178026802 19791209299968 CollatzConjecture.Row314Common34Coupons.wallet118,
  face 47681708338 48922361856 CollatzConjecture.Row314Shared54Coupons.wallet222,
  face 610084839674674 633318697598976 CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet1,
  face 3281910076882738 7599824371187712 CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet2,
  marked 494380306 603979776 (2^30) CollatzConjecture.Row314Shared54Coupons.carry84,
  marked 42692626 75497472 (2^30) CollatzConjecture.Row314Shared54Coupons.carry489,
  marked 705907090 9663676416 (2^30) CollatzConjecture.Row314Common34Coupons.carry1083,
  marked 4324814866 9663676416 (2^30) CollatzConjecture.Row314Common34Coupons.carry1413,
  marked 1871629714 14495514624 (2^30) CollatzConjecture.Row314Common34Coupons.carry1057,
  marked 6703467922 14495514624 (2^30) CollatzConjecture.Row314Common34Coupons.carry1584,
  marked 1454613778 19327352832 (2^30) CollatzConjecture.Row314Common34Coupons.carry147,
  marked 15807908242 19327352832 (2^30) CollatzConjecture.Row314Common34Coupons.carry1313,
  marked 21334695058 19327352832 (2^30) CollatzConjecture.Row314Shared54Coupons.carry155,
  marked 13844877202 38654705664 (2^30) CollatzConjecture.Row314Shared54Coupons.carry502,
  marked 55737767314 154618822656 (2^30) CollatzConjecture.Row314Common34Coupons.carry1113,
  marked 81922864402 154618822656 (2^30) CollatzConjecture.Row314Common34Coupons.carry378,
  marked 103905154450 154618822656 (2^30) CollatzConjecture.Row314Common34Coupons.carry1634,
  marked 188160333202 154618822656 (2^30) CollatzConjecture.Row314Common34Coupons.carry2617,
  marked 18919243666 173946175488 (2^30) CollatzConjecture.Row314Common13OriginalPriceCarry0.carry0,
  marked 41784395410 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry144,
  marked 53160625810 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry2071,
  marked 61111748242 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry171,
  marked 91815331474 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry2871,
  marked 149797389970 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry2872,
  marked 157748512402 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry143,
  marked 169124742802 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry1103,
  marked 4362825106 4831838208 (2^30) CollatzConjecture.Row314Shared54Coupons.carry76,
  marked 4871711314 4831838208 (2^30) CollatzConjecture.Row314Shared54Coupons.carry232,
  marked 5270234770 86973087744 (2^30) CollatzConjecture.Row314Shared54Coupons.carry486,
  marked 53588616850 86973087744 (2^30) CollatzConjecture.Row314Shared54Coupons.carry104,
  marked 63252293266 86973087744 (2^30) CollatzConjecture.Row314Shared54Coupons.carry183,
  marked 82579646098 86973087744 (2^30) CollatzConjecture.Row314Common34Coupons.carry666,
  marked 3620644498 10871635968 (2^30) CollatzConjecture.Row314Common34Coupons.carry274,
  marked 3791472274 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry106,
  marked 4828604050 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry40,
  marked 6207391378 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry363,
  marked 7244523154 10871635968 (2^30) CollatzConjecture.Row314Common34Coupons.carry275,
  marked 7415350930 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry255,
  marked 8452482706 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry467,
  marked 172013266 301989888 (2^30) CollatzConjecture.Row314Shared54Coupons.carry119,
  marked 20789905042 16307453952 (2^30) CollatzConjecture.Row314Shared54Coupons.carry130,
  marked 4262299282 21743271936 (2^30) CollatzConjecture.Row314Common13OriginalPriceCarry0.carry1,
  marked 9094137490 21743271936 (2^30) CollatzConjecture.Row314Common34Coupons.carry1858,
  marked 18757813906 21743271936 (2^30) CollatzConjecture.Row314Common13OriginalPriceCarry0.carry2,
  marked 932935762 5435817984 (2^30) CollatzConjecture.Row314Shared54Coupons.carry59,
  marked 2703173266 5435817984 (2^30) CollatzConjecture.Row314Common34Coupons.carry468,
  marked 3952834642 5435817984 (2^30) CollatzConjecture.Row314Common34Coupons.carry423,
  marked 192956050 2717908992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry149,
  marked 494945938 2717908992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry197,
  marked 1400915602 2717908992 (2^30) CollatzConjecture.Row314Shared54Coupons.carry145,
  marked 673662610 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry43,
  marked 824657554 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry14,
  marked 2930773906 1811939328 (2^30) CollatzConjecture.Row314Shared54Coupons.carry325,
  marked 17409682 21233664 (2^30) CollatzConjecture.Row314Shared54Coupons.carry6,
  marked 24487570 21233664 (2^30) CollatzConjecture.Row314Shared54Coupons.carry3,
  marked 297576082 679477248 (2^30) CollatzConjecture.Row314Common34Coupons.carry206,
  marked 373073554 679477248 (2^30) CollatzConjecture.Row314Common34Coupons.carry205,
  marked 524068498 679477248 (2^30) CollatzConjecture.Row314Common34Coupons.carry209,
  marked 826058386 679477248 (2^30) CollatzConjecture.Row314Shared54Coupons.carry256,
  marked 1597693330 859963392 (2^30) CollatzConjecture.Row314Common34Coupons.carry344,
  marked 25375900690 19327352832 (2^30) CollatzConjecture.Row314Shared54Coupons.carry102,
  face 21108399922 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet127,
  face 6259232818 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet67,
  face 129222917938 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet81,
  face 143387140402 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet75,
  face 9242551090 19327352832 CollatzConjecture.Row314Shared54Coupons.wallet91,
  face 145252638056242 237494511599616 CollatzConjecture.Row314Shared54Coupons.wallet34,
  face 27844853554 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet178,
  face 11934093106 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet158,
  face 33945011506 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet86,
  face 81030578482 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet19,
  face 589262690098 927712935936 CollatzConjecture.Row314Shared54Coupons.wallet11,
  face 6756124978 8153726976 CollatzConjecture.Row314Shared54Coupons.wallet72,
  face 1016603460658 2087354105856 CollatzConjecture.Row314Shared54Coupons.wallet166,
  face 5640606514 7247757312 CollatzConjecture.Row314Shared54Coupons.wallet524,
  face 152455474 339738624 CollatzConjecture.Row314Shared54Coupons.wallet401,
  face 414337330 8153726976 CollatzConjecture.Row314Shared54Coupons.wallet71,
  face 6391318834 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet392,
  face 808768306 7247757312 CollatzConjecture.Row314Shared54Coupons.wallet68,
  face 1430746619698 9895604649984 CollatzConjecture.Row314Shared54Coupons.wallet76,
  face 3662226226 19327352832 CollatzConjecture.Row314Shared54Coupons.wallet55,
  face 206332646194 618475290624 CollatzConjecture.Row314Shared54Coupons.wallet120,
  face 3029483314 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet164,
  face 1974445986610 2473901162496 CollatzConjecture.Row314Shared54Coupons.wallet506,
  face 38665594162 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet227,
  face 110936277298 154618822656 CollatzConjecture.Row314Shared54Coupons.wallet436,
  face 687961663282 4174708211712 CollatzConjecture.Row314Shared54Coupons.wallet185,
  face 8756107570 38654705664 CollatzConjecture.Row314Shared54Coupons.wallet399,
  face 4911881573170 7421703487488 CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet3,
  face 196875703090 231928233984 CollatzConjecture.Row314Shared54Coupons.wallet258,
  face 101322818866 309237645312 CollatzConjecture.Row314Shared54Coupons.wallet205,
  face 20472108850 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet99,
  face 31129325362 19327352832 CollatzConjecture.Row314Shared54Coupons.wallet176,
  marked 4057302034 4831838208 (2^30) CollatzConjecture.Row314Shared54Coupons.carry20,
  marked 2063730322 2038431744 (2^30) CollatzConjecture.Row314Shared54Coupons.carry171,
  face 39270972466 77309411328 CollatzConjecture.Row314Shared54Coupons.wallet267,
  marked 6068045458 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry443,
  marked 2417182354 21743271936 (2^30) CollatzConjecture.Row314Common34Coupons.carry2269,
  marked 220604050 679477248 (2^30) CollatzConjecture.Row314Shared54Coupons.carry122,
  marked 303548050 5435817984 (2^30) CollatzConjecture.Row314Shared54Coupons.carry384,
  marked 3652126354 10871635968 (2^30) CollatzConjecture.Row314Common34Coupons.carry993,
  marked 7276005010 10871635968 (2^30) CollatzConjecture.Row314Common34Coupons.carry992,
  marked 2444166802 10871635968 (2^30) CollatzConjecture.Row314Shared54Coupons.carry416,
  marked 10439284114 19327352832 (2^30) CollatzConjecture.Row314Shared54Coupons.carry254,
  marked 10335422098 43486543872 (2^30) CollatzConjecture.Row314Shared54Coupons.carry494,
  face 345209361202 463856467968 CollatzConjecture.Row314Common34Coupons.wallet1181,
  face 190590538546 463856467968 CollatzConjecture.Row314Common34Coupons.wallet1180,
  face 2666778418 4831838208 CollatzConjecture.Row314Shared54Coupons.wallet225,
  face 313507920178 618475290624 CollatzConjecture.Row314Common34Coupons.wallet511,
  face 15028864865074 19791209299968 CollatzConjecture.Row314Common13OriginalPriceFloor0.wallet4,
  face 35971715890 463856467968 CollatzConjecture.Row314Common34Coupons.wallet1182,
  marked 10419693202 21743271936 (2^30) CollatzConjecture.Row314Common34Coupons.carry1471,
  marked 29206162 191102976 (2^30) CollatzConjecture.Row314Common34Coupons.carry230,
  marked 119093806738 173946175488 (2^30) CollatzConjecture.Row314Common34Coupons.carry174,
  marked 938567314 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry201,
  marked 3171935890 21743271936 (2^30) CollatzConjecture.Row314Common34Coupons.carry1472,
  marked 15453703954 28991029248 (2^30) CollatzConjecture.Row314Shared54Coupons.carry434,
  marked 1511507602 5435817984 (2^30) CollatzConjecture.Row314Shared54Coupons.carry154,
  marked 485582482 1358954496 (2^30) CollatzConjecture.Row314Shared54Coupons.carry99,
  marked 1146843154 1207959552 (2^30) CollatzConjecture.Row314Common34Coupons.carry323]
theorem size000 : page000.size = 256 := rfl

def first (i : Fin 256) : StockEntry :=
  page000[i.val]'(size000.symm ▸ i.isLt)

theorem first_stock (i : Fin 256) (n : ℕ) :
    stock (val (first i).val n) = (first i).val.rate * val (first i).val n :=
  (first i).property n

#print axioms first_stock
end CollatzConjecture.Row314Common13CompactStock
