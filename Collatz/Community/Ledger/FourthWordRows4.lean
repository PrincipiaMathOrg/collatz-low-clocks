import Collatz.Community.Ledger.FourthMixedWordCheck
namespace CollatzConjecture.FourthWordRows4
open FourthMixedWordCheck
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
def row24 : Cell := ⟨75,81,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨26244548,28311552,0xdf3a4985134c21332766a8e78212cf8f1923b30478fd,0x38361c3706f469191ecb1d48cb003abbe63bec99de56f1276edb923514c9a34bf238f948b12⟩]⟩
private theorem ok24 : check row24 5462=true := by decide +kernel
def row25 : Cell := ⟨98,243,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0x312853c2ae8b80bc6d76282a117,0x8d533ebeae2c43033ac849b0f538ab465f8efcd2b4afc45151d94ce98f36d6e0f642389c462e9431a64a3d71,[⟨45711505,113246208,0x1695bb46a9e22f8b89e782,0x576b32552cb9ca176248780a⟩]⟩
private theorem ok25 : check row25 5462=true := by decide +kernel
def row26 : Cell := ⟨129,243,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨45118916,84934656,0x3e9e073725a16e1,0x1b018ae8⟩]⟩
private theorem ok26 : check row26 5462=true := by decide +kernel
def row27 : Cell := ⟨150,243,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨34972633,56623104,0x1695bb46a9e22f8b89e782,0x576b32552cb9ca176248780a⟩]⟩
private theorem ok27 : check row27 5462=true := by decide +kernel
def row28 : Cell := ⟨179,243,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0x312853c2ae8b80bc6d76282a117,0x8d533ebeae2c43033ac849b0f538ab465f8efcd2b4afc45151d94ce98f36d6e0f642389c462e9431a64a3d71,[⟨83460241,113246208,0x1902581e5505bbf940c3346bc033dafc0695,0x2ac543f3330fa10828c57345e5b4a1df2eda14e⟩]⟩
private theorem ok28 : check row28 5462=true := by decide +kernel
def row29 : Cell := ⟨210,243,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨73430468,84934656,0x29174ecce467f64a574d1b1a848b0b7a3,0x210511379974b⟩]⟩
private theorem ok29 : check row29 5462=true := by decide +kernel
def row30 : Cell := ⟨231,243,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨53847001,56623104,0x12979512a454667810cdc50d3bbe16562526ab719828034667a12839be83a3b4f6f8ffb6,0x1b52430b7a3c571f1b5e10e6c⟩]⟩
private theorem ok30 : check row30 5462=true := by decide +kernel
def rows := [row24,row25,row26,row27,row28,row29,row30]
theorem checked : rows.all (fun v=>check v 5462)=true := by
  simp only [rows,List.all_cons,List.all_nil,ok24,ok25,ok26,ok27,ok28,ok29,ok30,Bool.true_and]
end CollatzConjecture.FourthWordRows4
