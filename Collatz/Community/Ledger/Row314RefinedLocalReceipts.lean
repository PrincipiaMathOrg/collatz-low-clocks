import Collatz.Community.Ledger.AffineHelperChain

/-!
# Twelve compact affine Local chains for owners 2815 and 4095 (n-c1d24892c6)

Verbatim port of kelvinleung's locally checked receipts (SHA-256 199361a4…): the 12
`Chain.Valid` and `Chain.Small` statements for the one-hop (owner 2815) and two-hop
(owner 4095) chains. The `Used` and `¬Shield` integration is separate.
-/

namespace CollatzConjecture.Row314RefinedLocalReceipts
open AffineHelperChain (Chain)
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def chain_2815_0 : Chain := ⟨⟨66198710426891410,364791569817010176⟩,52,[⟨⟨33099355213446034,182395784908505088⟩,true,51,51⟩],52⟩
theorem chain_2815_0_valid : chain_2815_0.Valid := by decide +kernel
theorem chain_2815_0_small : chain_2815_0.Small := by decide +kernel

def chain_2815_1 : Chain := ⟨⟨157396602881143954,1459166279268040704⟩,54,[⟨⟨78698301440572306,729583139634020352⟩,true,53,53⟩],54⟩
theorem chain_2815_1_valid : chain_2815_1.Valid := by decide +kernel
theorem chain_2815_1_small : chain_2815_1.Small := by decide +kernel

def chain_2815_2 : Chain := ⟨⟨289137869918139538,729583139634020352⟩,53,[⟨⟨144568934959070098,364791569817010176⟩,true,52,52⟩],53⟩
theorem chain_2815_2_valid : chain_2815_2.Valid := by decide +kernel
theorem chain_2815_2_small : chain_2815_2.Small := by decide +kernel

def chain_2815_3 : Chain := ⟨⟨414447303170290834,729583139634020352⟩,53,[⟨⟨207223651585145746,364791569817010176⟩,true,52,52⟩],53⟩
theorem chain_2815_3_valid : chain_2815_3.Valid := by decide +kernel
theorem chain_2815_3_small : chain_2815_3.Small := by decide +kernel

def chain_2815_4 : Chain := ⟨⟨704583957606659218,729583139634020352⟩,53,[⟨⟨352291978803329938,364791569817010176⟩,true,52,52⟩],53⟩
theorem chain_2815_4_valid : chain_2815_4.Valid := by decide +kernel
theorem chain_2815_4_small : chain_2815_4.Small := by decide +kernel

def chain_2815_5 : Chain := ⟨⟨770508166547207314,1459166279268040704⟩,54,[⟨⟨385254083273603986,729583139634020352⟩,true,53,53⟩],54⟩
theorem chain_2815_5_valid : chain_2815_5.Valid := by decide +kernel
theorem chain_2815_5_small : chain_2815_5.Small := by decide +kernel

def chain_2815_6 : Chain := ⟨⟨912851800872547474,1459166279268040704⟩,54,[⟨⟨456425900436274066,729583139634020352⟩,true,53,53⟩],54⟩
theorem chain_2815_6_valid : chain_2815_6.Valid := by decide +kernel
theorem chain_2815_6_small : chain_2815_6.Small := by decide +kernel

def chain_2815_7 : Chain := ⟨⟨1201116794460664978,1459166279268040704⟩,54,[⟨⟨600558397230332818,729583139634020352⟩,true,53,53⟩],54⟩
theorem chain_2815_7_valid : chain_2815_7.Valid := by decide +kernel
theorem chain_2815_7_small : chain_2815_7.Small := by decide +kernel

def chain_2815_8 : Chain := ⟨⟨1326426227712816274,1459166279268040704⟩,54,[⟨⟨663213113856408466,729583139634020352⟩,true,53,53⟩],54⟩
theorem chain_2815_8_valid : chain_2815_8.Valid := by decide +kernel
theorem chain_2815_8_small : chain_2815_8.Small := by decide +kernel

def chain_2815_9 : Chain := ⟨⟨1360625437383160978,1459166279268040704⟩,54,[⟨⟨680312718691580818,729583139634020352⟩,true,53,53⟩],54⟩
theorem chain_2815_9_valid : chain_2815_9.Valid := by decide +kernel
theorem chain_2815_9_small : chain_2815_9.Small := by decide +kernel

def chain_4095_10 : Chain := ⟨⟨72365520112481062565541010,97922991388784963151200256⟩,80,[⟨⟨29813675583450144794770,40343029289202789384192⟩,true,64,64⟩, ⟨⟨2544100316454412355913874,3442605166011971360784384⟩,false,72,72⟩],80⟩
theorem chain_4095_10_valid : chain_4095_10.Valid := by decide +kernel
theorem chain_4095_10_small : chain_4095_10.Small := by decide +kernel

def chain_4095_11 : Chain := ⟨⟨1328535388208008138463212690,1566767862220559410419204096⟩,84,[⟨⟨547339713769778743568530,645488468627244630147072⟩,true,68,68⟩, ⟨⟨46706322241687786117941394,55081682656191541772550144⟩,false,76,76⟩],84⟩
theorem chain_4095_11_valid : chain_4095_11.Valid := by decide +kernel
theorem chain_4095_11_small : chain_4095_11.Small := by decide +kernel

end CollatzConjecture.Row314RefinedLocalReceipts
