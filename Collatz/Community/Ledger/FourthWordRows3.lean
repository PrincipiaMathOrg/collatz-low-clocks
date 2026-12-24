import Collatz.Community.Ledger.FourthMixedWordCheck
namespace CollatzConjecture.FourthWordRows3
open FourthMixedWordCheck
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
def row16 : Cell := ⟨23,27,0x34b341abda1d42e645e4f,0x644eb9a07282aa827edcd,false,0,0,[]⟩
private theorem ok16 : check row16 5462=true := by decide +kernel
def row17 : Cell := ⟨24,27,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨5612505,6291456,0x19ff268b67608e08,0xa9de2dabc2feb0203dbcd09561faa79adbfb⟩]⟩
private theorem ok17 : check row17 5462=true := by decide +kernel
def row18 : Cell := ⟨26,27,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0xa02dc669e39b60a36b22b100f9b62bec91babb3133bbcc51165e,0x332ed5674f4025168acaa01efb0cfd40c455ddd,[⟨12157073,12582912,0xaad149a772020f7561ce9290d808b0a20f6ab6f41123fddc8cd7ff4a4f093db5b07db7aaced9987b9ea42a158be1e289013,0x1c8295a1a06a2fd1477644f42b6ca127f9a⟩]⟩
private theorem ok18 : check row18 5462=true := by decide +kernel
def row19 : Cell := ⟨42,81,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨9806809,18874368,0x8720dbe47f6063,0x5099c88d16b⟩]⟩
private theorem ok19 : check row19 5462=true := by decide +kernel
def row20 : Cell := ⟨44,81,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0xc99f15c917a3e067006bbac7a7f2fb49a27f57b425fd7169a45981e,0x1916e7a2e40964656c1bef2b23daf993ada98a63843d0f53fb1441595766874fdd01e6558e2ca2b2eb66034ae952,[⟨20545681,37748736,0x8720dbe47f6063,0x5099c88d16b⟩]⟩
private theorem ok20 : check row20 5462=true := by decide +kernel
def row21 : Cell := ⟨48,243,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨16807364,84934656,0x87ea0943cda9ebb0,0x6e4eb6ef023⟩]⟩
private theorem ok21 : check row21 5462=true := by decide +kernel
def row22 : Cell := ⟨69,243,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨16098265,56623104,0x1902581e5505bbf940c3346bc033dafc0695,0x2ac543f3330fa10828c57345e5b4a1df2eda14e⟩]⟩
private theorem ok22 : check row22 5462=true := by decide +kernel
def row23 : Cell := ⟨71,81,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0xa198cdebc5367c21de8c34768fbe6,0x7b2160891e75f28a44548392a4d09864ba465bdd60,[⟨33128593,37748736,0x2c82ffd61bf2bb565d7584f2dfa094ba892e4ccec91a6dbea0c4ba076f,0x1ea8b926c0b6f5d7b1f292983baa454b9203dc91b9109f77c5fe79⟩]⟩
private theorem ok23 : check row23 5462=true := by decide +kernel
def rows := [row16,row17,row18,row19,row20,row21,row22,row23]
theorem checked : rows.all (fun v=>check v 5462)=true := by
  simp only [rows,List.all_cons,List.all_nil,ok16,ok17,ok18,ok19,ok20,ok21,ok22,ok23,Bool.true_and]
end CollatzConjecture.FourthWordRows3
