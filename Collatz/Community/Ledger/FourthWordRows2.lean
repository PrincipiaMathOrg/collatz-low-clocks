import Collatz.Community.Ledger.FourthMixedWordCheck
namespace CollatzConjecture.FourthWordRows2
open FourthMixedWordCheck
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
def row8 : Cell := ⟨8,27,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0x864e89fda4883277b,0x1188192ec3009f0db06ea64d4,[⟨3768465,12582912,0x818ab32d362bb7639ed3c7380dabbf5ddba30810e865485a15af,0x7dcd7139f362bc623e3ac76487527ac4ec1703e30641fc73089600c0b⟩]⟩
private theorem ok8 : check row8 5462=true := by decide +kernel
def row9 : Cell := ⟨9,27,0xc50912fb76b5f45aa9a60beb14629f3be4d,0x545ad9916f,false,0,0,[]⟩
private theorem ok9 : check row9 5462=true := by decide +kernel
def row10 : Cell := ⟨12,27,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨4224452,9437184,0x99d7a539c3521b0f88ed67a9f6,0xa49c02a567011ac7c3b⟩]⟩
private theorem ok10 : check row10 5462=true := by decide +kernel
def row11 : Cell := ⟨14,27,0x2695dd778fb7c08f1755ff1e98cec46d,0xb16c14e2a7bdcef40fef86c7344b051108ad0d253db,true,0x1a761463e1,0x2e38cadd70856bc0830056,[]⟩
private theorem ok11 : check row11 5462=true := by decide +kernel
def row12 : Cell := ⟨15,81,0x1a96c114f228d3b6171f0236d212e6ecfd749f529f,0x91c7e6de6bdf881,false,0,0,[⟨3515353,18874368,0x2c82ffd61bf2bb565d7584f2dfa094ba892e4ccec91a6dbea0c4ba076f,0x1ea8b926c0b6f5d7b1f292983baa454b9203dc91b9109f77c5fe79⟩]⟩
private theorem ok12 : check row12 5462=true := by decide +kernel
def row13 : Cell := ⟨17,243,0xfa6cc6a4139eba454a4591a2465977,0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6,true,0x312853c2ae8b80bc6d76282a117,0x8d533ebeae2c43033ac849b0f538ab465f8efcd2b4afc45151d94ce98f36d6e0f642389c462e9431a64a3d71,[⟨7962769,113246208,0x12979512a454667810cdc50d3bbe16562526ab719828034667a12839be83a3b4f6f8ffb6,0x1b52430b7a3c571f1b5e10e6c⟩]⟩
private theorem ok13 : check row13 5462=true := by decide +kernel
def row14 : Cell := ⟨18,27,0x2ea041bf000de06de2fb59ab2c1ba4c1994d8bd7ded307a1afbab,0x1ead19a9ca8c2506135d5ce7,false,0,0,[]⟩
private theorem ok14 : check row14 5462=true := by decide +kernel
def row15 : Cell := ⟨21,81,0x32713f055d3051dcbb6782bce88d20d44d1724a,0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600,false,0,0,[⟨7370180,28311552,0x4f87,0xf1c5d97371c⟩]⟩
private theorem ok15 : check row15 5462=true := by decide +kernel
def rows := [row8,row9,row10,row11,row12,row13,row14,row15]
theorem checked : rows.all (fun v=>check v 5462)=true := by
  simp only [rows,List.all_cons,List.all_nil,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,Bool.true_and]
end CollatzConjecture.FourthWordRows2
