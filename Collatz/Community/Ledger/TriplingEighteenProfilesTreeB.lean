import Mathlib
import Collatz.Community.Ledger.TriplingEighteenProfilesTreeA

/-! # The TriplingEighteenProfiles tree, part 2 -/

namespace CollatzConjecture.TriplingEighteenProfilesTree
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000

def q56 : NCover := patched TriplingClockThreeTree.p56 [12,14,15,16,19,20,25,99,100,101,103,105,120] 0x724b92a34a8f0334a8f0ef4a8d2a3b0cbc0cec32f34fc32e8b9e2e7c97e8b9f25f8b9cc8bb0b3c01cc8b322e8c8b8c8b322ec1ecc8b322cc8b322cc8b
theorem w56 : gSafe banned 38 38 q56 879 2592=true := by decide +kernel
def q57 : NCover := TriplingClockThreeTree.p57
theorem w57 : gSafe banned 38 38 q57 1743 2592=true := by decide +kernel
def q54 : NCover := .three q55 q56 q57
theorem w54 : gSafe banned 38 38 q54 15 864=true := three w55 w56 w57
def q58 : NCover := TriplingClockThreeTree.p58
theorem w58 : gSafe banned 38 38 q58 303 864=true := by decide +kernel
def q59 : NCover := TriplingClockThreeTree.p59
theorem w59 : gSafe banned 38 38 q59 591 864=true := by decide +kernel
def q53 : NCover := .three q54 q58 q59
theorem w53 : gSafe banned 38 38 q53 15 288=true := three w54 w58 w59
def q62 : NCover := TriplingClockThreeTree.p62
theorem w62 : gSafe banned 38 38 q62 159 1728=true := by decide +kernel
def q63 : NCover := TriplingClockThreeTree.p63
theorem w63 : gSafe banned 38 38 q63 1023 1728=true := by decide +kernel
def q61 : NCover := .two q62 q63
theorem w61 : gSafe banned 38 38 q61 159 864=true := two w62 w63
def q65 : NCover := TriplingClockThreeTree.p65
theorem w65 : gSafe banned 38 38 q65 447 2592=true := by decide +kernel
def q66 : NCover := TriplingClockThreeTree.p66
theorem w66 : gSafe banned 38 38 q66 1311 2592=true := by decide +kernel
def q67 : NCover := TriplingClockThreeTree.p67
theorem w67 : gSafe banned 38 38 q67 2175 2592=true := by decide +kernel
def q64 : NCover := .three q65 q66 q67
theorem w64 : gSafe banned 38 38 q64 447 864=true := three w65 w66 w67
def q69 : NCover := patched TriplingClockThreeTree.p69 [281] 0x6f9f
theorem w69 : gSafe banned 38 38 q69 735 2592=true := by decide +kernel
def q70 : NCover := TriplingClockThreeTree.p70
theorem w70 : gSafe banned 38 38 q70 1599 2592=true := by decide +kernel
def q71 : NCover := patched TriplingClockThreeTree.p71 [72] 0x6f9f
theorem w71 : gSafe banned 38 38 q71 2463 2592=true := by decide +kernel
def q68 : NCover := .three q69 q70 q71
theorem w68 : gSafe banned 38 38 q68 735 864=true := three w69 w70 w71
def q60 : NCover := .three q61 q64 q68
theorem w60 : gSafe banned 38 38 q60 159 288=true := three w61 w64 w68
def q52 : NCover := .two q53 q60
theorem w52 : gSafe banned 38 38 q52 15 144=true := two w53 w60
def q74 : NCover := TriplingClockThreeTree.p74
theorem w74 : gSafe banned 38 38 q74 63 1296=true := by decide +kernel
def q75 : NCover := patched TriplingClockThreeTree.p75 [71,91,94,97,100,101,104,105,107,108,116,117,121,122,123,124] 0x1ce2f38bce2f38bce2f38b1ab7a0fd4bfc93eb38bce2ece2f38bbfcf38bce2f38bce2f38bce2f38bce2d1b3d19ac66f
theorem w75 : gSafe banned 38 38 q75 495 1296=true := by decide +kernel
def q76 : NCover := patched TriplingClockThreeTree.p76 [61,62,63,72,77,78,79,80] 0x555751e7b365035c0ee1f187da5f397ce97ce97ce268e5f397ce5f397cc525c0f756dd4525c0f756de5f3461f6e1f5751e7b35703940ecbaf2cbb2ebcb2f2cbac18f063b2b7c18f063c18ec18ec18f063ca0f0635149703dd5b797cd6e1f4636f21356ed940d70355187c61f187c61f187eacc3be1ecc3b30ecc3b17fb17fb17fb17fc5ff333c5ff17faab17fc67f17fc5ff17fc5ff17fc5ff17fc5ff17f555703940d9ecdd47b87c61f4525c0f756de5f3
theorem w76 : gSafe banned 38 38 q76 927 1296=true := by decide +kernel
def q73 : NCover := .three q74 q75 q76
theorem w73 : gSafe banned 38 38 q73 63 432=true := three w74 w75 w76
def q78 : NCover := TriplingClockThreeTree.p78
theorem w78 : gSafe banned 38 38 q78 207 864=true := by decide +kernel
def q80 : NCover := patched TriplingClockThreeTree.p80 [50,51,52,101,116,200,224,225,227,228,249,332] 0x6f9f304b03defb355f5c90fc0f75c8d583f8c7ec0f7bf7cc7ec0f7bf7ec8ff23f31fb03defdf66a7244303dddfb9e87c26e7a1de87c91eb16bc5af38fc5aec5af38fc5ae2c1f183b1832c1cb07c9bef9f566a7244303dddfb555d3600d5d360fd5f5c90fc0f75c8f37fc83f35f
theorem w80 : gSafe banned 38 38 q80 639 1728=true := by decide +kernel
def q81 : NCover := TriplingClockThreeTree.p81
theorem w81 : gSafe banned 38 38 q81 1503 1728=true := by decide +kernel
def q79 : NCover := .two q80 q81
theorem w79 : gSafe banned 38 38 q79 639 864=true := two w80 w81
def q77 : NCover := .two q78 q79
theorem w77 : gSafe banned 38 38 q77 207 432=true := two w78 w79
def q84 : NCover := patched TriplingClockThreeTree.p84 [106] 0x6f9f
theorem w84 : gSafe banned 38 38 q84 351 2592=true := by decide +kernel
def q86 : NCover := patched TriplingClockThreeTree.p86 [1,4] 0x1be7ef9f
theorem w86 : gSafe banned 38 38 q86 1215 5184=true := by decide +kernel
def q87 : NCover := patched TriplingClockThreeTree.p87 [43] 0x1271303dd4b7
theorem w87 : gSafe banned 38 38 q87 3807 5184=true := by decide +kernel
def q85 : NCover := .two q86 q87
theorem w85 : gSafe banned 38 38 q85 1215 2592=true := two w86 w87
def q88 : NCover := patched TriplingClockThreeTree.p88 [28,44,57,67,114] 0x7097be7eb1cbc72f003c72f1cbcd8ec72ec72f1cbc00f1cb
theorem w88 : gSafe banned 38 38 q88 2079 2592=true := by decide +kernel
def q83 : NCover := .three q84 q85 q88
theorem w83 : gSafe banned 38 38 q83 351 864=true := three w84 w85 w88
def q89 : NCover := patched TriplingClockThreeTree.p89 [35,61,124] 0x1730f697f56ef83fd55bbe0ffa5fd2f9b03df14fcc3f153
theorem w89 : gSafe banned 38 38 q89 783 864=true := by decide +kernel
def q82 : NCover := .two q83 q89
theorem w82 : gSafe banned 38 38 q82 351 432=true := two w83 w89
def q72 : NCover := .three q73 q77 q82
theorem w72 : gSafe banned 38 38 q72 63 144=true := three w73 w77 w82
def q91 : NCover := TriplingClockThreeTree.p91
theorem w91 : gSafe banned 38 38 q91 111 288=true := by decide +kernel
def q93 : NCover := patched TriplingClockThreeTree.p93 [83,85,86,87,88,89,125,127,128,129,131,138,144,161,170,180,201,256,257,284,296] 0x55461f5319303ddbd3721f1db4525c0f756dcc0ac0f75d9f1b7805f36f4c14c8c7bdcdbfdcbe5efebcc1ef9fcbff12fc04f10bc3ff2df5c6dd5cddf1db187d302b03dd767c81e0175c6deb06bb06bc1aec1af0d3c1af06bb06bac1aec1af163c1af06bc1af06bc1af06b805d805dc6dd4c0ac0f75d9f2075cddf1db187d6b067ac19ec19f067b067c19ec19f2e7c19f067c19f067c19f067ac19f067c10f067c19f1b7805ef9fcdbf36fcdbf36fcdbf36f
theorem w93 : gSafe banned 38 38 q93 255 864=true := by decide +kernel
def q94 : NCover := patched TriplingClockThreeTree.p94 [0,41,47,48,49,50,51,52,54,55] 0x731f0fdf243c90c3f7c90f243b107c90f24360175549a5c0f76f4dc87ac3cd49bc3cf0f3c3cc61f5620f277149703dd5b7c6dd71b7aa240e240f147240c903240c903240c9038903cb6c903240e017
theorem w94 : gSafe banned 38 38 q94 543 864=true := by decide +kernel
def q95 : NCover := patched TriplingClockThreeTree.p95 [8,11,20,123,127,236,277,285,288,290] 0x5a805e805d036f21f805e017805e01771b757277620c525c0f756dd187d49a5c0f76f4dc8755c0e5035d479ecef9f5bfdd325303dd5cbbdecc14c8c7bdcecdbf36fb36fcdbecdbf36fb19bcdbf36fc8eda017a017a017a0173d0cf43805e017805d5149703dd5b758834520c0f75bfd883569c879c87721e721cf43721dc87721dc874be3c0f7bf5f0175cbbe7b365035c0e187e187c61f861f861f3d0cf43187c61fb073c6dec6df1b7b1b7c6dec6dcf433d0d71b7ab087c31f087c21f087c21ec21f087ac21f087b087c1df087c21f087805f36fccdef9f
theorem w95 : gSafe banned 38 38 q95 831 864=true := by decide +kernel
def q92 : NCover := .three q93 q94 q95
theorem w92 : gSafe banned 38 38 q92 255 288=true := three w93 w94 w95
def q90 : NCover := .two q91 q92
theorem w90 : gSafe banned 38 38 q90 111 144=true := two w91 w92
def q51 : NCover := .three q52 q72 q90
theorem w51 : gSafe banned 38 38 q51 15 48=true := three w52 w72 w90
def q97 : NCover := TriplingClockThreeTree.p97
theorem w97 : gSafe banned 38 38 q97 31 144=true := by decide +kernel
def q101 : NCover := patched TriplingClockThreeTree.p101 [50,121] 0x1ccaf15f
theorem w101 : gSafe banned 38 38 q101 79 2592=true := by decide +kernel
def q103 : NCover := patched TriplingClockThreeTree.p103 [15,19,31] 0x14a5f4a738cd5c0f752de335703dd4b7335703dd4b78ca6c0f752dcc86c0f752dccd5c0f752de32c703dd4b732a303dd4b71bde31bf03dd4b79bbf328703dd4b79bbfc80dbbf87e731eb03dd4b73313c69f00b208703dd4f3
theorem w103 : gSafe banned 38 38 q103 1375 5184=true := by decide +kernel
def q104 : NCover := TriplingClockThreeTree.p104
theorem w104 : gSafe banned 38 38 q104 3967 5184=true := by decide +kernel
def q102 : NCover := .two q103 q104
theorem w102 : gSafe banned 38 38 q102 1375 2592=true := two w103 w104
def q100 : NCover := .two q101 q102
theorem w100 : gSafe banned 38 38 q100 79 1296=true := two w101 w102
def q105 : NCover := patched TriplingClockThreeTree.p105 [66,69] 0x155beaf2975c82efc7311b03dd4b729cca5f208703dd4f3
theorem w105 : gSafe banned 38 38 q105 511 1296=true := by decide +kernel

end CollatzConjecture.TriplingEighteenProfilesTree
