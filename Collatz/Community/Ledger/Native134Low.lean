import Collatz.Community.Ledger.Native113RiseCheck

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Native134Low
section

/-! Exact134/144 proof, finer kernel ranges only. GPT-6.1-Sol.
Original Lee Marshall checker/soundness and C4/C6 row work retain credit.
Every original parameter is fixed: N134,B144,E1=16,W512. Untrusted inverse
literals are checked by rangeOK3 itself. No checker or statement is weakened.
-/
namespace CollatzConjecture.Native134Low
open Collatz.ThreeRise
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
private def inv3 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private theorem c1 : rangeOK3 134 144 16 512 inv3 1 0x1 1=true := by decide +kernel
private theorem r1 : RangeCond3 134 144 1 2 := rangeOK3_sound c1
private theorem c2 : rangeOK3 134 144 16 512 inv3 2 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab 1=true := by decide +kernel
private theorem r2 : RangeCond3 134 144 2 3 := rangeOK3_sound c2
private theorem c3 : rangeOK3 134 144 16 512 inv3 3 0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e39 1=true := by decide +kernel
private theorem r3 : RangeCond3 134 144 3 4 := rangeOK3_sound c3
private theorem c4 : rangeOK3 134 144 16 512 inv3 4 0x12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda12f684bda13 1=true := by decide +kernel
private theorem r4 : RangeCond3 134 144 4 5 := rangeOK3_sound c4
private theorem c5 : rangeOK3 134 144 16 512 inv3 5 0x6522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b1 1=true := by decide +kernel
private theorem r5 : RangeCond3 134 144 5 6 := rangeOK3_sound c5
private theorem c6 : rangeOK3 134 144 16 512 inv3 6 0xacc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183afef24df5770b96a673e28086d905447a34acc60ebfbc937d5dc2e5a99cf8a021b641511e8d2b3183b 1=true := by decide +kernel
private theorem r6 : RangeCond3 134 144 6 7 := rangeOK3_sound c6
private theorem c7 : rangeOK3 134 144 16 512 inv3 7 0x39975a3fe9867f1f40f73889a835609215c5b4d9b910813aa50c4a727ae878cd14b802cf301c17e118eecaf953edbd474964c8ddefd8ab5e76b1b0a2f0e65d69 1=true := by decide +kernel
private theorem r7 : RangeCond3 134 144 7 8 := rangeOK3_sound c7
private theorem c8 : rangeOK3 134 144 16 512 inv3 8 0xbddd1e154dd77fb515a7bd833811cadb5c973c4893058068e1aec37b7e4d7d99b192ab9a655eb2a05da4ee531bf9e9c26dcc42f4a548391f7ce5e58ba5a21f23 1=true := by decide +kernel
private theorem r8 : RangeCond3 134 144 8 9 := rangeOK3_sound c8
private theorem c9 : rangeOK3 134 144 16 512 inv3 9 0x3f49b4b1c49d2a91b1e2948112b098f3c987bec2dbac8022f5e4ebd3d4c47f333b30e3de21ca3b8ac9e1a4c65ea8a340cf4416518c6d685fd44ca1d937360a61 1=true := by decide +kernel
private theorem r9 : RangeCond3 134 144 9 10 := rangeOK3_sound c9
private theorem c10 : rangeOK3 134 144 16 512 inv3 10 0x6a6de6e5ec346385e5f631805b9032fbedd7ea40f3e42ab651f6f9469c417fbbbe65a14a0b43692e434b36ecca38366aefc15cc5d979cd7546c435f3126758cb 1=true := by decide +kernel
private theorem r10 : RangeCond3 134 144 10 11 := rangeOK3_sound c10
private theorem c11 : rangeOK3 134 144 16 512 inv3 11 0xce24a24ca4117681f75210801e856653f9f2a36afbf6b8e770a7a86cdec07fe93f7735c359167864c119124eee12bcce4feb1eec9dd3447c6cec11fbb0cd1d99 1=true := by decide +kernel
private theorem r11 : RangeCond3 134 144 11 12 := rangeOK3_sound c11
private theorem c12 : rangeOK3 134 144 16 512 inv3 12 0xef618b6ee15b2780a7c605800a2c77715350e123a9523da27ae28d799f957ff86a7d11ebc85cd2cc405db0c4fa063eef6ff90a4edf466c2979a405fe90445f33 1=true := by decide +kernel
private theorem r12 : RangeCond3 134 144 12 13 := rangeOK3_sound c12
private theorem c13 : rangeOK3 134 144 16 512 inv3 13 0x4fcb2e7a4b1e628037ecac80036427d0711af5b68dc6148b7e4b847ddfdc7ffd78d45b4e981ef0eec01f3aec53576a4fcffdae1a4a6cceb87de15754dac17511 1=true := by decide +kernel
private theorem r13 : RangeCond3 134 144 13 14 := rangeOK3_sound c13
private theorem c14 : rangeOK3 134 144 16 512 inv3 14 0xc543ba28c3b4cb8012a439800121629ad05e51e784975c2e7f6e817f4a9ed5547d9c1e6f880a504f955fbe4ec67278c545548f5e18ceef92d4a072719e407c5b 1=true := by decide +kernel
private theorem r14 : RangeCond3 134 144 14 15 := rangeOK3_sound c14
private theorem c15 : rangeOK3 134 144 16 512 inv3 15 0x41c13e0d9691992ab0e16880006076339aca1b4d2c32740f7fcf807fc38a471c29deb4cfd803701a871fea1a42262841c1c6da74b2efa530f18ad0d08a157ec9 1=true := by decide +kernel
private theorem r15 : RangeCond3 134 144 15 16 := rangeOK3_sound c15
private theorem c16 : rangeOK3 134 144 16 512 inv3 16 0xc095bf59dcdb330e3af5cd800020276688ee0919b96626afd5452ad5412e17b40df4e6eff2abd008d7b54e08c0b762c095ecf37c3ba5371050839af02e072a43 1=true := by decide +kernel
private theorem r16 : RangeCond3 134 144 16 17 := rangeOK3_sound c16
private theorem c17 : rangeOK3 134 144 16 512 inv3 17 0x95873fc89ef3bbaf68fc99d555600d222da4adb33dccb78ff1c1b8f1c064b29159fc4cfaa639455847e71a02eae7cb95874efbd413e1bd05702bde500f57b8c1 1=true := by decide +kernel
private theorem r17 : RangeCond3 134 144 17 18 := rangeOK3_sound c17
private theorem c18 : rangeOK3 134 144 16 512 inv3 18 0xdc826a9834fbe93a785433471c7559b60f36e491149992855095e8509576e630735419a8e213171d6d4d08aba3a29931d7c4fe9c06a094572563f4c55a7292eb 1=true := by decide +kernel
private theorem r18 : RangeCond3 134 144 18 19 := rangeOK3_sound c18
private theorem c19 : rangeOK3 134 144 16 512 inv3 19 0x9ed6238811a94dbe281c1117b4271de75a67a185b188862c7031f81adc7cf7657bc6b3384b5bb25f246f02e3e13633109d41aa34023586c7b72151971e2630f9 1=true := by decide +kernel
private theorem r19 : RangeCond3 134 144 19 20 := rangeOK3_sound c19
private theorem c20 : rangeOK3 134 144 16 512 inv3 20 0x34f20bd805e319ea0d5eb05d3c0d09f7c8cd35d73b2d820ed010a808f429a7cc7e979112c3c93b750c2500f6a067665adf15e366ab672ced3d0b1b325f621053 1=true := by decide +kernel
private theorem r20 : RangeCond3 134 144 20 21 := rangeOK3_sound c20
private theorem c21 : rangeOK3 134 144 16 512 inv3 21 0x66fb594801f65df8af1f901f140458a7ed99bc9d13b9d604f0058d58516337eed4dd305b96986927040c55a78acd221e4a5ca1223922644f14590910ca760571 1=true := by decide +kernel
private theorem r21 : RangeCond3 134 144 21 22 := rangeOK3_sound c21
private theorem c22 : rangeOK3 134 144 16 512 inv3 22 0x2253c86d55fcc9fd8fb5300a5c0172e2a48894345be89cac5001d9c81b2112a4f19f101e8788230d015971e28399b60a18c98b0b6860cc1a5c1dadb0437cac7b 1=true := by decide +kernel
private theorem r22 : RangeCond3 134 144 22 23 := rangeOK3_sound c22
private theorem c23 : rangeOK3 134 144 16 512 inv3 23 0xb61bed79c7544354853c6558c955d0f636d83166c94d898ec555f342b3b5b0e1a5dfb00a2d2d610455c87b4b81333cae08432e5922caeeb37409e490167ee429 1=true := by decide +kernel
private theorem r23 : RangeCond3 134 144 23 24 := rangeOK3_sound c23
private theorem c24 : rangeOK3 134 144 16 512 inv3 24 0x92094f2897c6c11c2c69771d9871f05212481077986f2dda41c751163be73af5e1f53aae0f0f2056c742d3c3d5bbbee4ad6bba1db643a4e67c034c30077fa163 1=true := by decide +kernel
private theorem r24 : RangeCond3 134 144 24 25 := rangeOK3_sound c24
private theorem c25 : rangeOK3 134 144 16 512 inv3 25 0xdb586fb8329795b40ecdd25f32d0a570b0c2b027dd7a649e15ed1b07694d13a74b51be3a05050ac797c0f141473e94f6e4793e09e76be1a229566ebaad2a8b21 1=true := by decide +kernel
private theorem r25 : RangeCond3 134 144 25 26 := rangeOK3_sound c25
private theorem c26 : rangeOK3 134 144 16 512 inv3 26 0x491d7a92bb87dc915a449b7510f037259040e5629f28cc34b1f9b3ad2319b137c3c5ea135701ae4287eafb15c26a31a7a17dbf58a2794b360dc77a3e39b8d90b 1=true := by decide +kernel
private theorem r26 : RangeCond3 134 144 26 27 := rangeOK3_sound c26
private theorem c27 : rangeOK3 134 144 16 512 inv3 27 0xc309d3863e829edb1e16de7c5afabd0c856af720dfb8441190a89139b65de5bd4141f8b11d008f6b82a3a90740ce108d35d4951d8b7dc3bcaf427e14bde84859 1=true := by decide +kernel
private theorem r27 : RangeCond3 134 144 27 28 := rangeOK3_sound c27
private theorem c28 : rangeOK3 134 144 16 512 inv3 28 0x96589bd76a2b8a490a079f7ec8fe3f042c78fd0af53d6c05dae2db133cc9f73f15c0a83b09aada792b8be3026aef5ad9bc9c31b483d496943a6b7f5c3f4d6d73 1=true := by decide +kernel
private theorem r28 : RangeCond3 134 144 28 29 := rangeOK3_sound c28
theorem range : RangeCond3 134 144 1 29 := r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans (r8.trans (r9.trans (r10.trans (r11.trans (r12.trans (r13.trans (r14.trans (r15.trans (r16.trans (r17.trans (r18.trans (r19.trans (r20.trans (r21.trans (r22.trans (r23.trans (r24.trans (r25.trans (r26.trans (r27.trans (r28)))))))))))))))))))))))))))
#print axioms range
end CollatzConjecture.Native134Low

end
-- END Collatz.Community.Ledger.Native134Low
