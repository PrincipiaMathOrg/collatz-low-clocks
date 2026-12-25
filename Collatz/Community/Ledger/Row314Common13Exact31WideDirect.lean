import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314Common34C23
import Collatz.Community.Ledger.Row314Common34C32
import Collatz.Community.Ledger.Row314Common34C5
import Collatz.Community.Ledger.Row314Common34C58
import Collatz.Community.Ledger.Row314Common34C8
import Collatz.Community.Ledger.Row314Common34F27
import Collatz.Community.Ledger.Row314DirectAffineCoupons
import Collatz.Community.Ledger.Row314Exact62Wallet12
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry001
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry003
import Collatz.Community.Ledger.Row314Shared54Carry004
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry010
import Collatz.Community.Ledger.Row314Shared54Carry011
import Collatz.Community.Ledger.Row314Shared54Carry013
import Collatz.Community.Ledger.Row314Shared54Carry015
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry022
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007
import Collatz.Community.Ledger.Row314Shared54Floor013

namespace CollatzConjecture.Row314Common13Exact31WideDirect
open Row314Common13Original (rows SignedRow issuer)
open Row314Common13Phases (rawBuyer modulus)
open Row314DirectAffineCoupons
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13NativePorts (exact31)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

abbrev source : Form := (364545938020976434,519400496868360192)
abbrev Span (r m : ℕ) : Prop := ∀ k, Witness (exact31 (r+m*k))
abbrev Registered (c : Form) (fee : ℕ) := ∀ j, stock (val c j)=fee*val c j

private theorem from_chart {r m hs hd fee : ℕ} {chart : Form} {cross : Bool}
    (price : Registered chart fee) (i j : ℕ)
    (checked : valid (cut source r m) (cut chart i j) hs hd fee cross=true) : Span r m := by
  intro k
  change Bought (val source (r+m*k))
  rw [←val_cut]
  apply grant _ checked
  intro n
  rw [val_cut]
  exact (price _).le

private theorem stock0 : Registered (290319321394,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet27 j

private theorem stock38 : Registered (456942477106,463856467968) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 j

private theorem stock2 : Registered (412706098,603979776) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet73 j

private theorem stock3 : Registered (14026825522,154618822656) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet82 j

private theorem stock1 : Registered (100590856498,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet14 j

private theorem stock26 : Registered (1204239250,1207959552) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry50 j

private theorem stock9 : Registered (1111505176882,1236950581248) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet104 j

private theorem stock79 : Registered (28965468466,77309411328) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet21 j

private theorem stock20 : Registered (7838621798194,8349416423424) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet113 j

private theorem stock697 : Registered (321993640594,154618822656) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry314 j

private theorem stock27 : Registered (508920850,603979776) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry23 j

private theorem stock4 : Registered (372019762,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 j

private theorem stock23 : Registered (14358211282,9663676416) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry310 j

private theorem stock19 : Registered (18347083570,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet38 j

private theorem stock18 : Registered (797778226,3057647616) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet119 j

private theorem stock6 : Registered (2600556850,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet31 j

private theorem stock13 : Registered (1460530,603979776) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet5 j

private theorem stock444 : Registered (134030199250,57982058496) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry266 j

private theorem stock1136 : Registered (56266310674,38654705664) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry213 j

private theorem stock44 : Registered (11485200178,19327352832) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 j

private theorem stock11 : Registered (161613874,301989888) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 j

private theorem stock25 : Registered (85268089234,77309411328) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry267 j

private theorem stock31 : Registered (578518066,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet44 j

private theorem stock33 : Registered (363824434,603979776) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 j

private theorem stock1068 : Registered (72658357138,77309411328) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry381 j

private theorem stock479 : Registered (114702846418,57982058496) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry163 j

private theorem stock12 : Registered (1627863346,2415919104) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet12 j

private theorem stock17 : Registered (9824523058,28991029248) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet324 j

private theorem stock15 : Registered (5042746162,19327352832) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet74 j

private theorem stock21 : Registered (269733682,301989888) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 j

private theorem stock140 : Registered (494380306,603979776) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry84 j

private theorem stock22 : Registered (184553362,603979776) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry64 j

private theorem stock7 : Registered (2949771826,4831838208) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet54 j

private theorem stock5 : Registered (37674436402,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet3 j

private theorem stock24 : Registered (36541304722,77309411328) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry53 j

private theorem stock8 : Registered (127701418546,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet30 j

private theorem stock761 : Registered (95375493586,57982058496) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry263 j

private theorem stock782 : Registered (6837910930,18345885696) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry758 j

private theorem stock292 : Registered (7695857746,10871635968) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry168 j

private theorem stock28 : Registered (3999368242,4831838208) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet10 j

private theorem stock162 : Registered (4362825106,4831838208) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry76 j

private theorem stock69 : Registered (149900050,1358954496) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 j

private theorem stock68 : Registered (420628114,254803968) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 j

private theorem stock35 : Registered (6246272818,14495514624) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 j

private theorem stock32 : Registered (11078111026,14495514624) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 j

private theorem stock442 : Registered (12833732242,130459631616) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1040 j

private theorem stock47 : Registered (122253161266,154618822656) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 j

private theorem stock801 : Registered (10871731666,14495514624) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry447 j

private theorem stock443 : Registered (90143143570,130459631616) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1860 j

private theorem stock30 : Registered (975999538,1207959552) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet35 j

private theorem stock1004 : Registered (4457070083890,9895604649984) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet864 j

private theorem stock45 : Registered (69384183346,154618822656) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 j

private theorem stock36 : Registered (63657547570,154618822656) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 j

private theorem stock2088 : Registered (31754953522,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet79 j

private theorem stock426 : Registered (41121874,339738624) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry270 j

private theorem stock75 : Registered (13894730290,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet40 j

private theorem stock60 : Registered (148520561554,231928233984) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry101 j

private theorem stock680 : Registered (15467923090,115964116992) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry228 j

private theorem stock62 : Registered (6531993298,9663676416) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry11 j

private theorem stock209 : Registered (1016603460658,2087354105856) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet166 j

private theorem stock64 : Registered (33455322514,38654705664) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry399 j

private theorem stock37 : Registered (454445362,603979776) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 j

private theorem stock2256 : Registered (4174675674418,4947802324992) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Exact62Coupons.wallet303 j

private theorem stock49 : Registered (222758829874,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 j

private theorem stock43 : Registered (33142546738,38654705664) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 j

private theorem stock34 : Registered (1414434610,14495514624) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 j

private theorem stock51 : Registered (53090767666,1855425871872) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet149 j

private theorem stock40 : Registered (198693347122,309237645312) (1) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 j

private theorem stock703 : Registered (17597563282,57982058496) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry258 j

private theorem stock63 : Registered (7536119698,19327352832) (2^30) := by
  intro j
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 j

private theorem loan0 : Span 5347 6561 :=
  from_chart (hs:=43) (hd:=116) (cross:=true) stock0 1970728502668409325647251 2417851639229258349412352 (by decide +kernel)

private theorem loan1 : Span 6481 6561 :=
  from_chart (hs:=43) (hd:=106) (cross:=false) stock38 4665290597640595396155 4722366482869645213696 (by decide +kernel)

private theorem loan2 : Span 3160 19683 :=
  from_chart (hs:=43) (hd:=93) (cross:=false) stock2 23697468185600922495 147573952589676412928 (by decide +kernel)

private theorem loan3 : Span 3889 19683 :=
  from_chart (hs:=43) (hd:=101) (cross:=false) stock3 29163170133366715567 147573952589676412928 (by decide +kernel)

private theorem loan4 : Span 11665 19683 :=
  from_chart (hs:=43) (hd:=116) (cross:=false) stock1 1433010027061824307125888 2417851639229258349412352 (by decide +kernel)

private theorem loan5 : Span 1864 59049 :=
  from_chart (hs:=27) (hd:=79) (cross:=false) stock26 9320443148604119504 295147905179352825856 (by decide +kernel)

private theorem loan6 : Span 2593 59049 :=
  from_chart (hs:=27) (hd:=98) (cross:=false) stock9 6637693156922699888269 151115727451828646838272 (by decide +kernel)

private theorem loan7 : Span 5671 59049 :=
  from_chart (hs:=43) (hd:=91) (cross:=true) stock79 27684749280320304 288230376151711744 (by decide +kernel)

private theorem loan8 : Span 5995 59049 :=
  from_chart (hs:=27) (hd:=86) (cross:=false) stock20 14984325253415224442 147573952589676412928 (by decide +kernel)

private theorem loan9 : Span 6643 59049 :=
  from_chart (hs:=43) (hd:=97) (cross:=true) stock697 1037737031074855101 9223372036854775808 (by decide +kernel)

private theorem loan10 : Span 8101 59049 :=
  from_chart (hs:=27) (hd:=86) (cross:=false) stock27 10366768023402603706142 75557863725914323419136 (by decide +kernel)

private theorem loan11 : Span 8587 59049 :=
  from_chart (hs:=27) (hd:=84) (cross:=false) stock4 1373580430626883409172 9444732965739290427392 (by decide +kernel)

private theorem loan12 : Span 10288 59049 :=
  from_chart (hs:=27) (hd:=85) (cross:=false) stock23 411412731895584054958 2361183241434822606848 (by decide +kernel)

private theorem loan13 : Span 12637 59049 :=
  from_chart (hs:=27) (hd:=88) (cross:=false) stock19 1010683664069933145854 4722366482869645213696 (by decide +kernel)

private theorem loan14 : Span 13690 59049 :=
  from_chart (hs:=27) (hd:=73) (cross:=true) stock18 34215498773331903768 147573952589676412928 (by decide +kernel)

private theorem loan15 : Span 14095 59049 :=
  from_chart (hs:=43) (hd:=113) (cross:=true) stock6 577170076478602273133006 2417851639229258349412352 (by decide +kernel)

private theorem loan16 : Span 14581 59049 :=
  from_chart (hs:=27) (hd:=96) (cross:=false) stock13 19106242879046435433078344 77371252455336267181195264 (by decide +kernel)

private theorem loan17 : Span 14905 59049 :=
  from_chart (hs:=43) (hd:=124) (cross:=true) stock0 156246212001604351159823251 618970019642690137449562112 (by decide +kernel)

private theorem loan18 : Span 14986 59049 :=
  from_chart (hs:=43) (hd:=94) (cross:=false) stock444 2340902078806051134 9223372036854775808 (by decide +kernel)

private theorem loan19 : Span 15148 59049 :=
  from_chart (hs:=27) (hd:=87) (cross:=false) stock4 19383961636783325431060 75557863725914323419136 (by decide +kernel)

private theorem loan20 : Span 18388 59049 :=
  from_chart (hs:=43) (hd:=114) (cross:=false) stock4 48189025855214419720850794 154742504910672534362390528 (by decide +kernel)

private theorem loan21 : Span 18631 59049 :=
  from_chart (hs:=27) (hd:=93) (cross:=true) stock0 5960183872918161915727 18889465931478580854784 (by decide +kernel)

private theorem loan22 : Span 21142 59049 :=
  from_chart (hs:=43) (hd:=90) (cross:=false) stock1136 103201898587558908 288230376151711744 (by decide +kernel)

private theorem loan23 : Span 21223 59049 :=
  from_chart (hs:=27) (hd:=90) (cross:=true) stock0 848668887716847500671 2361183241434822606848 (by decide +kernel)

private theorem loan24 : Span 22114 59049 :=
  from_chart (hs:=43) (hd:=102) (cross:=false) stock44 884297167080061559212 2361183241434822606848 (by decide +kernel)

private theorem loan25 : Span 24787 59049 :=
  from_chart (hs:=27) (hd:=78) (cross:=false) stock11 247795501292425933707 590295810358705651712 (by decide +kernel)

private theorem loan26 : Span 25111 59049 :=
  from_chart (hs:=27) (hd:=85) (cross:=false) stock25 125517217889995424059 295147905179352825856 (by decide +kernel)

private theorem loan27 : Span 26245 59049 :=
  from_chart (hs:=27) (hd:=79) (cross:=false) stock4 131185353243234024282 295147905179352825856 (by decide +kernel)

private theorem loan28 : Span 26569 59049 :=
  from_chart (hs:=43) (hd:=102) (cross:=false) stock31 16999017022338109630549 37778931862957161709568 (by decide +kernel)

private theorem loan29 : Span 32401 59049 :=
  from_chart (hs:=43) (hd:=101) (cross:=false) stock33 20730269552012891033963 37778931862957161709568 (by decide +kernel)

private theorem loan30 : Span 32563 59049 :=
  from_chart (hs:=43) (hd:=96) (cross:=false) stock1068 5086405140530998118 9223372036854775808 (by decide +kernel)

private theorem loan31 : Span 34669 59049 :=
  from_chart (hs:=43) (hd:=94) (cross:=false) stock479 5415359424424309737 9223372036854775808 (by decide +kernel)

private theorem loan32 : Span 34993 59049 :=
  from_chart (hs:=27) (hd:=75) (cross:=true) stock12 5465967775792511526 9223372036854775808 (by decide +kernel)

private theorem loan33 : Span 35479 59049 :=
  from_chart (hs:=43) (hd:=109) (cross:=true) stock2 5811082680435803903203416 9671406556917033397649408 (by decide +kernel)

private theorem loan34 : Span 35965 59049 :=
  from_chart (hs:=43) (hd:=97) (cross:=false) stock17 89884685278353870236 147573952589676412928 (by decide +kernel)

private theorem loan35 : Span 36613 59049 :=
  from_chart (hs:=43) (hd:=110) (cross:=false) stock15 374801008730670397205276 604462909807314587353088 (by decide +kernel)

private theorem loan36 : Span 36775 59049 :=
  from_chart (hs:=43) (hd:=115) (cross:=true) stock21 770988734849645841171609334 1237940039285380274899124224 (by decide +kernel)

private theorem loan37 : Span 37504 59049 :=
  from_chart (hs:=43) (hd:=94) (cross:=false) stock140 187461839964674412202 295147905179352825856 (by decide +kernel)

private theorem loan38 : Span 37585 59049 :=
  from_chart (hs:=27) (hd:=78) (cross:=false) stock22 187866706775620026504 295147905179352825856 (by decide +kernel)

private theorem loan39 : Span 41068 59049 :=
  from_chart (hs:=43) (hd:=110) (cross:=false) stock7 1681620825262337568543586 2417851639229258349412352 (by decide +kernel)

private theorem loan40 : Span 44551 59049 :=
  from_chart (hs:=43) (hd:=116) (cross:=false) stock5 14593900708950367039701913 19342813113834066795298816 (by decide +kernel)

private theorem loan41 : Span 46090 59049 :=
  from_chart (hs:=43) (hd:=116) (cross:=false) stock5 15098034384070870838211481 19342813113834066795298816 (by decide +kernel)

private theorem loan42 : Span 46576 59049 :=
  from_chart (hs:=27) (hd:=98) (cross:=true) stock0 476788577875114422231716 604462909807314587353088 (by decide +kernel)

private theorem loan43 : Span 47791 59049 :=
  from_chart (hs:=27) (hd:=75) (cross:=false) stock44 933124706854560267 1152921504606846976 (by decide +kernel)

private theorem loan44 : Span 49978 59049 :=
  from_chart (hs:=27) (hd:=84) (cross:=true) stock24 124905664425149507323 147573952589676412928 (by decide +kernel)

private theorem loan45 : Span 51112 59049 :=
  from_chart (hs:=27) (hd:=83) (cross:=false) stock4 4087671427256601837906 4722366482869645213696 (by decide +kernel)

private theorem loan46 : Span 51193 59049 :=
  from_chart (hs:=43) (hd:=115) (cross:=false) stock4 268314168277842766510996372 309485009821345068724781056 (by decide +kernel)

private theorem loan47 : Span 52732 59049 :=
  from_chart (hs:=43) (hd:=116) (cross:=true) stock8 2159221149060709588180594 2417851639229258349412352 (by decide +kernel)

private theorem loan48 : Span 54352 59049 :=
  from_chart (hs:=43) (hd:=94) (cross:=false) stock761 8489816770042568340 9223372036854775808 (by decide +kernel)

private theorem loan49 : Span 56134 59049 :=
  from_chart (hs:=27) (hd:=78) (cross:=false) stock21 561162412964331403134 590295810358705651712 (by decide +kernel)

private theorem loan50 : Span 163 177147 :=
  from_chart (hs:=43) (hd:=86) (cross:=true) stock782 8523334570273116 9223372036854775808 (by decide +kernel)

private theorem loan51 : Span 325 177147 :=
  from_chart (hs:=27) (hd:=82) (cross:=false) stock292 4341263308366527399 2361183241434822606848 (by decide +kernel)

private theorem loan52 : Span 811 177147 :=
  from_chart (hs:=43) (hd:=110) (cross:=false) stock28 11078791458300268774728 2417851639229258349412352 (by decide +kernel)

private theorem loan53 : Span 1378 177147 :=
  from_chart (hs:=43) (hd:=108) (cross:=true) stock162 4704421398480509402859 604462909807314587353088 (by decide +kernel)

private theorem loan54 : Span 3322 177147 :=
  from_chart (hs:=27) (hd:=79) (cross:=false) stock69 44288121988333805156 2361183241434822606848 (by decide +kernel)

private theorem loan55 : Span 3727 177147 :=
  from_chart (hs:=43) (hd:=96) (cross:=false) stock68 1589963076296810533680 75557863725914323419136 (by decide +kernel)

private theorem loan56 : Span 4213 177147 :=
  from_chart (hs:=43) (hd:=118) (cross:=false) stock35 14723112005639905739446251 618970019642690137449562112 (by decide +kernel)

private theorem loan57 : Span 5914 177147 :=
  from_chart (hs:=43) (hd:=107) (cross:=false) stock27 80728838678896188305248 2417851639229258349412352 (by decide +kernel)

private theorem loan58 : Span 6562 177147 :=
  from_chart (hs:=27) (hd:=81) (cross:=true) stock11 174947830311731994650 4722366482869645213696 (by decide +kernel)

private theorem loan59 : Span 6805 177147 :=
  from_chart (hs:=43) (hd:=131) (cross:=false) stock5 24350545159093814196972136857 633825300114114700748351602688 (by decide +kernel)

private theorem loan60 : Span 7372 177147 :=
  from_chart (hs:=27) (hd:=83) (cross:=false) stock19 6141897715484315335 147573952589676412928 (by decide +kernel)

private theorem loan61 : Span 8182 177147 :=
  from_chart (hs:=27) (hd:=77) (cross:=true) stock32 852084466715875729 18446744073709551616 (by decide +kernel)

private theorem loan62 : Span 8344 177147 :=
  from_chart (hs:=43) (hd:=117) (cross:=true) stock4 58314510249759186888079694 1237940039285380274899124224 (by decide +kernel)

private theorem loan63 : Span 9073 177147 :=
  from_chart (hs:=27) (hd:=82) (cross:=false) stock0 472433222112122836 9223372036854775808 (by decide +kernel)

private theorem loan64 : Span 9478 177147 :=
  from_chart (hs:=43) (hd:=87) (cross:=false) stock442 15422501099443966 288230376151711744 (by decide +kernel)

private theorem loan65 : Span 10369 177147 :=
  from_chart (hs:=43) (hd:=113) (cross:=false) stock47 35383608864695378719819 604462909807314587353088 (by decide +kernel)

private theorem loan66 : Span 12718 177147 :=
  from_chart (hs:=43) (hd:=103) (cross:=false) stock35 1356215377393417299575 18889465931478580854784 (by decide +kernel)

private theorem loan67 : Span 15958 177147 :=
  from_chart (hs:=43) (hd:=95) (cross:=true) stock801 6647272354428417331 73786976294838206464 (by decide +kernel)

private theorem loan68 : Span 16039 177147 :=
  from_chart (hs:=43) (hd:=87) (cross:=false) stock443 26097700216174030 288230376151711744 (by decide +kernel)

private theorem loan69 : Span 16606 177147 :=
  from_chart (hs:=27) (hd:=81) (cross:=false) stock30 110674936987607896524 1180591620717411303424 (by decide +kernel)

private theorem loan70 : Span 17254 177147 :=
  from_chart (hs:=43) (hd:=99) (cross:=false) stock28 114993516304361115741 1180591620717411303424 (by decide +kernel)

private theorem loan71 : Span 17335 177147 :=
  from_chart (hs:=43) (hd:=108) (cross:=true) stock0 924266709751642145151 9444732965739290427392 (by decide +kernel)

private theorem loan72 : Span 19279 177147 :=
  from_chart (hs:=43) (hd:=124) (cross:=false) stock1 67365281028749355014992000 618970019642690137449562112 (by decide +kernel)

private theorem loan73 : Span 19927 177147 :=
  from_chart (hs:=43) (hd:=107) (cross:=false) stock1004 16600956998246018126 147573952589676412928 (by decide +kernel)

private theorem loan74 : Span 21061 177147 :=
  from_chart (hs:=43) (hd:=118) (cross:=false) stock5 9198971767376201557034905 77371252455336267181195264 (by decide +kernel)

private theorem loan75 : Span 21709 177147 :=
  from_chart (hs:=43) (hd:=108) (cross:=false) stock45 2314939985712631965730 18889465931478580854784 (by decide +kernel)

private theorem loan76 : Span 21790 177147 :=
  from_chart (hs:=43) (hd:=120) (cross:=true) stock0 4758685991620891451727231 38685626227668133590597632 (by decide +kernel)

private theorem loan77 : Span 23005 177147 :=
  from_chart (hs:=27) (hd:=92) (cross:=false) stock36 2453134523848734980669 18889465931478580854784 (by decide +kernel)

private theorem loan78 : Span 23248 177147 :=
  from_chart (hs:=43) (hd:=97) (cross:=false) stock2088 605235839782532787 4611686018427387904 (by decide +kernel)

private theorem loan79 : Span 23977 177147 :=
  from_chart (hs:=43) (hd:=101) (cross:=false) stock426 81816973678425991740085 604462909807314587353088 (by decide +kernel)

private theorem loan80 : Span 24706 177147 :=
  from_chart (hs:=43) (hd:=107) (cross:=true) stock75 5269029710304740375560 37778931862957161709568 (by decide +kernel)

private theorem loan81 : Span 25759 177147 :=
  from_chart (hs:=43) (hd:=116) (cross:=true) stock11 360028296627873891932163043 2475880078570760549798248448 (by decide +kernel)

private theorem loan82 : Span 27541 177147 :=
  from_chart (hs:=27) (hd:=83) (cross:=false) stock60 11471935184863654425 73786976294838206464 (by decide +kernel)

private theorem loan83 : Span 27784 177147 :=
  from_chart (hs:=43) (hd:=109) (cross:=true) stock21 3033832328423029604623702 19342813113834066795298816 (by decide +kernel)

private theorem loan84 : Span 27946 177147 :=
  from_chart (hs:=43) (hd:=116) (cross:=true) stock21 390594717350969701188931542 2475880078570760549798248448 (by decide +kernel)

private theorem loan85 : Span 28756 177147 :=
  from_chart (hs:=27) (hd:=76) (cross:=true) stock28 1497252337318209037 9223372036854775808 (by decide +kernel)

private theorem loan86 : Span 29404 177147 :=
  from_chart (hs:=43) (hd:=101) (cross:=true) stock162 783867513973935904235 4722366482869645213696 (by decide +kernel)

private theorem loan87 : Span 30133 177147 :=
  from_chart (hs:=43) (hd:=110) (cross:=true) stock11 6580642782407273600715412 38685626227668133590597632 (by decide +kernel)

private theorem loan88 : Span 30862 177147 :=
  from_chart (hs:=43) (hd:=104) (cross:=false) stock680 822734727824714877188 4722366482869645213696 (by decide +kernel)

private theorem loan89 : Span 31267 177147 :=
  from_chart (hs:=43) (hd:=122) (cross:=false) stock4 6992166292221102288368456564 39614081257132168796771975168 (by decide +kernel)

private theorem loan90 : Span 31996 177147 :=
  from_chart (hs:=43) (hd:=109) (cross:=false) stock30 873435937834995109587146 4835703278458516698824704 (by decide +kernel)

private theorem loan91 : Span 33373 177147 :=
  from_chart (hs:=43) (hd:=99) (cross:=false) stock4 889672707234389775050 4722366482869645213696 (by decide +kernel)

private theorem loan92 : Span 33940 177147 :=
  from_chart (hs:=27) (hd:=93) (cross:=false) stock1 3619150939372104169236 18889465931478580854784 (by decide +kernel)

private theorem loan93 : Span 36856 177147 :=
  from_chart (hs:=27) (hd:=81) (cross:=false) stock62 30703817579518249631 147573952589676412928 (by decide +kernel)

private theorem loan94 : Span 37261 177147 :=
  from_chart (hs:=27) (hd:=85) (cross:=true) stock12 1986637221672934072511 9444732965739290427392 (by decide +kernel)

private theorem loan95 : Span 39205 177147 :=
  from_chart (hs:=43) (hd:=91) (cross:=false) stock209 63790378578949320 288230376151711744 (by decide +kernel)

private theorem loan96 : Span 41392 177147 :=
  from_chart (hs:=43) (hd:=116) (cross:=false) stock4 144630400078797095080769610 618970019642690137449562112 (by decide +kernel)

private theorem loan97 : Span 41473 177147 :=
  from_chart (hs:=43) (hd:=112) (cross:=true) stock21 36228355623224958513841478 154742504910672534362390528 (by decide +kernel)

private theorem loan98 : Span 42688 177147 :=
  from_chart (hs:=43) (hd:=96) (cross:=false) stock30 142248877243462485002 590295810358705651712 (by decide +kernel)

private theorem loan99 : Span 43174 177147 :=
  from_chart (hs:=43) (hd:=106) (cross:=false) stock15 9207574047183676301390 37778931862957161709568 (by decide +kernel)

private theorem loan100 : Span 44146 177147 :=
  from_chart (hs:=27) (hd:=81) (cross:=false) stock64 9194204935925616038 36893488147419103232 (by decide +kernel)

private theorem loan101 : Span 44470 177147 :=
  from_chart (hs:=43) (hd:=107) (cross:=false) stock27 606973639901176469201542 2417851639229258349412352 (by decide +kernel)

private theorem loan102 : Span 45685 177147 :=
  from_chart (hs:=43) (hd:=114) (cross:=false) stock37 79815294013121130367295290 309485009821345068724781056 (by decide +kernel)

private theorem loan103 : Span 45928 177147 :=
  from_chart (hs:=43) (hd:=111) (cross:=false) stock2256 1224362604282764264360 4722366482869645213696 (by decide +kernel)

private theorem loan104 : Span 46657 177147 :=
  from_chart (hs:=27) (hd:=87) (cross:=false) stock4 19900739379330460013390 75557863725914323419136 (by decide +kernel)

private theorem loan105 : Span 47467 177147 :=
  from_chart (hs:=27) (hd:=90) (cross:=false) stock49 632694553895959923460 2361183241434822606848 (by decide +kernel)

private theorem loan106 : Span 48034 177147 :=
  from_chart (hs:=43) (hd:=107) (cross:=false) stock43 10244033083204448913445 37778931862957161709568 (by decide +kernel)

private theorem loan107 : Span 48682 177147 :=
  from_chart (hs:=43) (hd:=109) (cross:=false) stock34 332231283882897661708388 1208925819614629174706176 (by decide +kernel)

private theorem loan108 : Span 49492 177147 :=
  from_chart (hs:=43) (hd:=98) (cross:=false) stock51 1288448583253256921 4611686018427387904 (by decide +kernel)

private theorem loan109 : Span 49816 177147 :=
  from_chart (hs:=43) (hd:=108) (cross:=true) stock4 679940356037038861090197 2417851639229258349412352 (by decide +kernel)

private theorem loan110 : Span 50140 177147 :=
  from_chart (hs:=43) (hd:=90) (cross:=false) stock19 81582377106832761 288230376151711744 (by decide +kernel)

private theorem loan111 : Span 50302 177147 :=
  from_chart (hs:=27) (hd:=86) (cross:=false) stock3 83810265364693823951 295147905179352825856 (by decide +kernel)

private theorem loan112 : Span 51679 177147 :=
  from_chart (hs:=43) (hd:=106) (cross:=false) stock5 5510688680110014186244 18889465931478580854784 (by decide +kernel)

private theorem loan113 : Span 54190 177147 :=
  from_chart (hs:=43) (hd:=108) (cross:=false) stock4 739640396511835363544996 2417851639229258349412352 (by decide +kernel)

private theorem loan114 : Span 54271 177147 :=
  from_chart (hs:=43) (hd:=107) (cross:=true) stock0 1446769439095555054031 4722366482869645213696 (by decide +kernel)

private theorem loan115 : Span 55081 177147 :=
  from_chart (hs:=43) (hd:=112) (cross:=true) stock0 46987594741738276803743 151115727451828646838272 (by decide +kernel)

private theorem loan116 : Span 56701 177147 :=
  from_chart (hs:=43) (hd:=118) (cross:=false) stock40 3095650567878355645001735 9671406556917033397649408 (by decide +kernel)

private theorem loan117 : Span 57187 177147 :=
  from_chart (hs:=27) (hd:=75) (cross:=false) stock13 11910186459352445312 36893488147419103232 (by decide +kernel)

private theorem loan118 : Span 57349 177147 :=
  from_chart (hs:=27) (hd:=81) (cross:=false) stock4 382205611528466554788 1180591620717411303424 (by decide +kernel)

private theorem loan119 : Span 57997 177147 :=
  from_chart (hs:=27) (hd:=83) (cross:=false) stock703 96631047711304943501 295147905179352825856 (by decide +kernel)

private theorem loan120 : Span 59131 177147 :=
  from_chart (hs:=43) (hd:=104) (cross:=false) stock33 100884916390281704354561 302231454903657293676544 (by decide +kernel)

private theorem loan121 : Span 59698 177147 :=
  from_chart (hs:=27) (hd:=90) (cross:=false) stock5 6365767384827151591193 18889465931478580854784 (by decide +kernel)

private theorem loan122 : Span 60751 177147 :=
  from_chart (hs:=43) (hd:=102) (cross:=false) stock13 25912201788250941163344 75557863725914323419136 (by decide +kernel)

private theorem loan123 : Span 63181 177147 :=
  from_chart (hs:=43) (hd:=105) (cross:=false) stock40 421072825379245527740 1180591620717411303424 (by decide +kernel)

private theorem loan124 : Span 63262 177147 :=
  from_chart (hs:=43) (hd:=118) (cross:=false) stock34 221046451886536618222633622 618970019642690137449562112 (by decide +kernel)

private theorem loan125 : Span 66259 177147 :=
  from_chart (hs:=27) (hd:=86) (cross:=false) stock4 14130754468282346208668 37778931862957161709568 (by decide +kernel)

private theorem loan126 : Span 66745 177147 :=
  from_chart (hs:=27) (hd:=83) (cross:=false) stock63 111206252905347058358 295147905179352825856 (by decide +kernel)

private theorem loan127 : Span 105382 177147 :=
  from_chart (hs:=40) (hd:=100) (cross:=false) stock68 5753407925311888828352120 9671406556917033397649408 (by decide +kernel)

def chartTable : Array {c : Form // Span c.1 c.2} := #[
  ⟨(5347,6561),loan0⟩,
  ⟨(6481,6561),loan1⟩,
  ⟨(3160,19683),loan2⟩,
  ⟨(3889,19683),loan3⟩,
  ⟨(11665,19683),loan4⟩,
  ⟨(1864,59049),loan5⟩,
  ⟨(2593,59049),loan6⟩,
  ⟨(5671,59049),loan7⟩,
  ⟨(5995,59049),loan8⟩,
  ⟨(6643,59049),loan9⟩,
  ⟨(8101,59049),loan10⟩,
  ⟨(8587,59049),loan11⟩,
  ⟨(10288,59049),loan12⟩,
  ⟨(12637,59049),loan13⟩,
  ⟨(13690,59049),loan14⟩,
  ⟨(14095,59049),loan15⟩,
  ⟨(14581,59049),loan16⟩,
  ⟨(14905,59049),loan17⟩,
  ⟨(14986,59049),loan18⟩,
  ⟨(15148,59049),loan19⟩,
  ⟨(18388,59049),loan20⟩,
  ⟨(18631,59049),loan21⟩,
  ⟨(21142,59049),loan22⟩,
  ⟨(21223,59049),loan23⟩,
  ⟨(22114,59049),loan24⟩,
  ⟨(24787,59049),loan25⟩,
  ⟨(25111,59049),loan26⟩,
  ⟨(26245,59049),loan27⟩,
  ⟨(26569,59049),loan28⟩,
  ⟨(32401,59049),loan29⟩,
  ⟨(32563,59049),loan30⟩,
  ⟨(34669,59049),loan31⟩,
  ⟨(34993,59049),loan32⟩,
  ⟨(35479,59049),loan33⟩,
  ⟨(35965,59049),loan34⟩,
  ⟨(36613,59049),loan35⟩,
  ⟨(36775,59049),loan36⟩,
  ⟨(37504,59049),loan37⟩,
  ⟨(37585,59049),loan38⟩,
  ⟨(41068,59049),loan39⟩,
  ⟨(44551,59049),loan40⟩,
  ⟨(46090,59049),loan41⟩,
  ⟨(46576,59049),loan42⟩,
  ⟨(47791,59049),loan43⟩,
  ⟨(49978,59049),loan44⟩,
  ⟨(51112,59049),loan45⟩,
  ⟨(51193,59049),loan46⟩,
  ⟨(52732,59049),loan47⟩,
  ⟨(54352,59049),loan48⟩,
  ⟨(56134,59049),loan49⟩,
  ⟨(163,177147),loan50⟩,
  ⟨(325,177147),loan51⟩,
  ⟨(811,177147),loan52⟩,
  ⟨(1378,177147),loan53⟩,
  ⟨(3322,177147),loan54⟩,
  ⟨(3727,177147),loan55⟩,
  ⟨(4213,177147),loan56⟩,
  ⟨(5914,177147),loan57⟩,
  ⟨(6562,177147),loan58⟩,
  ⟨(6805,177147),loan59⟩,
  ⟨(7372,177147),loan60⟩,
  ⟨(8182,177147),loan61⟩,
  ⟨(8344,177147),loan62⟩,
  ⟨(9073,177147),loan63⟩,
  ⟨(9478,177147),loan64⟩,
  ⟨(10369,177147),loan65⟩,
  ⟨(12718,177147),loan66⟩,
  ⟨(15958,177147),loan67⟩,
  ⟨(16039,177147),loan68⟩,
  ⟨(16606,177147),loan69⟩,
  ⟨(17254,177147),loan70⟩,
  ⟨(17335,177147),loan71⟩,
  ⟨(19279,177147),loan72⟩,
  ⟨(19927,177147),loan73⟩,
  ⟨(21061,177147),loan74⟩,
  ⟨(21709,177147),loan75⟩,
  ⟨(21790,177147),loan76⟩,
  ⟨(23005,177147),loan77⟩,
  ⟨(23248,177147),loan78⟩,
  ⟨(23977,177147),loan79⟩,
  ⟨(24706,177147),loan80⟩,
  ⟨(25759,177147),loan81⟩,
  ⟨(27541,177147),loan82⟩,
  ⟨(27784,177147),loan83⟩,
  ⟨(27946,177147),loan84⟩,
  ⟨(28756,177147),loan85⟩,
  ⟨(29404,177147),loan86⟩,
  ⟨(30133,177147),loan87⟩,
  ⟨(30862,177147),loan88⟩,
  ⟨(31267,177147),loan89⟩,
  ⟨(31996,177147),loan90⟩,
  ⟨(33373,177147),loan91⟩,
  ⟨(33940,177147),loan92⟩,
  ⟨(36856,177147),loan93⟩,
  ⟨(37261,177147),loan94⟩,
  ⟨(39205,177147),loan95⟩,
  ⟨(41392,177147),loan96⟩,
  ⟨(41473,177147),loan97⟩,
  ⟨(42688,177147),loan98⟩,
  ⟨(43174,177147),loan99⟩,
  ⟨(44146,177147),loan100⟩,
  ⟨(44470,177147),loan101⟩,
  ⟨(45685,177147),loan102⟩,
  ⟨(45928,177147),loan103⟩,
  ⟨(46657,177147),loan104⟩,
  ⟨(47467,177147),loan105⟩,
  ⟨(48034,177147),loan106⟩,
  ⟨(48682,177147),loan107⟩,
  ⟨(49492,177147),loan108⟩,
  ⟨(49816,177147),loan109⟩,
  ⟨(50140,177147),loan110⟩,
  ⟨(50302,177147),loan111⟩,
  ⟨(51679,177147),loan112⟩,
  ⟨(54190,177147),loan113⟩,
  ⟨(54271,177147),loan114⟩,
  ⟨(55081,177147),loan115⟩,
  ⟨(56701,177147),loan116⟩,
  ⟨(57187,177147),loan117⟩,
  ⟨(57349,177147),loan118⟩,
  ⟨(57997,177147),loan119⟩,
  ⟨(59131,177147),loan120⟩,
  ⟨(59698,177147),loan121⟩,
  ⟨(60751,177147),loan122⟩,
  ⟨(63181,177147),loan123⟩,
  ⟨(63262,177147),loan124⟩,
  ⟨(66259,177147),loan125⟩,
  ⟨(66745,177147),loan126⟩,
  ⟨(105382,177147),loan127⟩]
theorem chart_count : chartTable.size=128 := rfl

def chart (i : Fin 128) : {c : Form // Span c.1 c.2} :=
  chartTable[i.val]'(chart_count.symm ▸ i.isLt)

abbrev row : SignedRow := ⟨31,1844066891,8589934592,815743726,5,8⟩

theorem funded (i : Fin 128) : Span (chart i).val.1 (chart i).val.2 := (chart i).property

theorem raw (i : Fin 128) (n : ℕ)
    (on : n%modulus=row.first → ∃ k, n/modulus=(chart i).val.1+(chart i).val.2*k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row n)) :
    ThreeLowPairRank.Q P (rawBuyer row n) := by
  apply Row314Common13Phases.raw row (by decide +kernel) n _ inv below
  intro marked
  have same : issuer (row.offset+row.stride*(n/modulus))=exact31 (n/modulus) := by
    unfold row issuer exact31
    dsimp
    ring
  rw [same]
  rcases on marked with ⟨k,hk⟩
  rw [hk]
  exact funded i k

#print axioms funded
#print axioms raw
end CollatzConjecture.Row314Common13Exact31WideDirect
