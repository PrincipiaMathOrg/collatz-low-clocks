import Collatz.Community.Ledger.FourthMixedWordCheck
namespace CollatzConjecture.FourthWordRows1
open FourthMixedWordCheck
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
def row0 : Cell := ⟨0,27,0x2bec70d97aa8f36,0xa3b5c2f6a38c658cdb0a,false,0,0,[]⟩
private theorem ok0 : check row0 5462=true := by decide +kernel
def row1 : Cell := ⟨1,9,0xd1aff167d5093a922b6b785b47fafaa290cada4f,0x13694ee2bdf68cbc2f0ac46fab1b87240296e51,false,0,0,[⟨284756,2359296,0x99d7a539c3521b0f88ed67a9f6,0xa49c02a567011ac7c3b⟩]⟩
private theorem ok1 : check row1 5462=true := by decide +kernel
def row2 : Cell := ⟨2,9,0x806beb4438889ba7d7b4567bb9caa1a4,0x1c8650c27c0d60ce939d51c,false,0,0,[]⟩
private theorem ok2 : check row2 5462=true := by decide +kernel
def row3 : Cell := ⟨3,27,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨1078724,9437184,0x922f6cc963ff5ba99fe,0x118d7d41cfd9cde66⟩]⟩
private theorem ok3 : check row3 5462=true := by decide +kernel
def row4 : Cell := ⟨4,9,0xd1aff167d5093a922b6b785b47fafaa290cada4f,0x13694ee2bdf68cbc2f0ac46fab1b87240296e51,false,0,0,[⟨1071188,2359296,0xbdc3905294425f7273b3a6ead84facf1cd9783de6f7b444c64c4d2c55b7d5324efa5,0x275b4afc7087c60f531d5c6b742a5d98a309d9a39055507d4c0a4adcfa⟩,⟨952167,2097152,0x4bb5e824c184,0x1c4377e26a8f90a⟩]⟩
private theorem ok4 : check row4 5462=true := by decide +kernel
def row5 : Cell := ⟨5,27,0x16e3b607de8d794966b3af2925124,0x528575719f247ff94,true,0x1a761463e1,0x2e38cadd70856bc0830056,[]⟩
private theorem ok5 : check row5 5462=true := by decide +kernel
def row6 : Cell := ⟨6,27,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨1418201,6291456,0xaad149a772020f7561ce9290d808b0a20f6ab6f41123fddc8cd7ff4a4f093db5b07db7aaced9987b9ea42a158be1e289013,0x1c8295a1a06a2fd1477644f42b6ca127f9a⟩]⟩
private theorem ok6 : check row6 5462=true := by decide +kernel
def row7 : Cell := ⟨7,9,0xd1aff167d5093a922b6b785b47fafaa290cada4f,0x13694ee2bdf68cbc2f0ac46fab1b87240296e51,false,0,0,[⟨1857620,2359296,0x922f6cc963ff5ba99fe,0x118d7d41cfd9cde66⟩]⟩
private theorem ok7 : check row7 5462=true := by decide +kernel
def rows := [row0,row1,row2,row3,row4,row5,row6,row7]
theorem checked : rows.all (fun v=>check v 5462)=true := by
  simp only [rows,List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.true_and]
end CollatzConjecture.FourthWordRows1
