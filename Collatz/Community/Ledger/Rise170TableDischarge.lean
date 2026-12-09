import Collatz.Community.Ledger.TwoRise570Discharge
import Collatz.Community.Ledger.Native113RiseRows
import Collatz.Community.Ledger.Native134High

/- Single consolidated publication of concrete 170 inputs.
Alick/Marshall checker/soundness, source206/247 numerical bounds,
C6 prior98/113 local proof, and existing Native134 authors retain credit.
The same finite inverse-cylinder arithmetic motivates these computations;
the all-r recursive threshold evaluator is not asserted formalized here. -/


namespace CollatzConjecture.Rise170Data86_95
open Collatz.ThreeRise
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
private def inv3 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private def seed0 : Nat := 0x1
private theorem checked0 : rangeOK3 86 95 16 512 inv3 1 seed0 4=true := by decide +kernel
private theorem range0 : RangeCond3 86 95 1 5 := rangeOK3_sound checked0
private def seed1 : Nat := 0x6522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b1
private theorem checked1 : rangeOK3 86 95 16 512 inv3 5 seed1 4=true := by decide +kernel
private theorem range1 : RangeCond3 86 95 5 9 := rangeOK3_sound checked1
private def seed2 : Nat := 0x3f49b4b1c49d2a91b1e2948112b098f3c987bec2dbac8022f5e4ebd3d4c47f333b30e3de21ca3b8ac9e1a4c65ea8a340cf4416518c6d685fd44ca1d937360a61
private theorem checked2 : rangeOK3 86 95 16 512 inv3 9 seed2 4=true := by decide +kernel
private theorem range2 : RangeCond3 86 95 9 13 := rangeOK3_sound checked2
private def seed3 : Nat := 0x4fcb2e7a4b1e628037ecac80036427d0711af5b68dc6148b7e4b847ddfdc7ffd78d45b4e981ef0eec01f3aec53576a4fcffdae1a4a6cceb87de15754dac17511
private theorem checked3 : rangeOK3 86 95 16 512 inv3 13 seed3 4=true := by decide +kernel
private theorem range3 : RangeCond3 86 95 13 17 := rangeOK3_sound checked3
private def seed4 : Nat := 0x95873fc89ef3bbaf68fc99d555600d222da4adb33dccb78ff1c1b8f1c064b29159fc4cfaa639455847e71a02eae7cb95874efbd413e1bd05702bde500f57b8c1
private theorem checked4 : rangeOK3 86 95 16 512 inv3 17 seed4 4=true := by decide +kernel
private theorem range4 : RangeCond3 86 95 17 21 := rangeOK3_sound checked4
private def seed5 : Nat := 0x66fb594801f65df8af1f901f140458a7ed99bc9d13b9d604f0058d58516337eed4dd305b96986927040c55a78acd221e4a5ca1223922644f14590910ca760571
private theorem checked5 : rangeOK3 86 95 16 512 inv3 21 seed5 4=true := by decide +kernel
private theorem range5 : RangeCond3 86 95 21 25 := rangeOK3_sound checked5
private def seed6 : Nat := 0xdb586fb8329795b40ecdd25f32d0a570b0c2b027dd7a649e15ed1b07694d13a74b51be3a05050ac797c0f141473e94f6e4793e09e76be1a229566ebaad2a8b21
private theorem checked6 : rangeOK3 86 95 16 512 inv3 25 seed6 4=true := by decide +kernel
private theorem range6 : RangeCond3 86 95 25 29 := rangeOK3_sound checked6
private def seed7 : Nat := 0xdcc833f278b92e1858ad352a42ff6a56b97da9ae51bf2401f3a0f3b11443526a5c958d690338f37db92ea100ce4fc8f33edebb3c2bf18786be23d51ebfc479d1
private theorem checked7 : rangeOK3 86 95 16 512 inv3 29 seed7 4=true := by decide +kernel
private theorem range7 : RangeCond3 86 95 29 33 := rangeOK3_sound checked7
private def seed8 : Nat := 0xff90b1a104a6a1c11737dde413ca43aee5d87708791ba4ca4bb2f986ed4985c21a6d4d99000a2f40c31389e390c4ef849551c31a06dd0e50ad039a55b6840181
private theorem checked8 : rangeOK3 86 95 16 512 inv3 33 seed8 4=true := by decide +kernel
private theorem range8 : RangeCond3 86 95 33 37 := rangeOK3_sound checked8
private def seed9 : Nat := 0x8b0e6da655640851656c25813c4b303e3567cee6d21676f904185540e029fe7da7d51a3df032b1922ea7bf54fb775e9c8043613935d029435dca50eaef4a5231
private theorem checked9 : rangeOK3 86 95 16 512 inv3 37 seed9 4=true := by decide +kernel
private theorem range9 : RangeCond3 86 95 37 41 := rangeOK3_sound checked9
private def seed10 : Nat := 0xbf58ac0536c85898b566788fd15642f74959c68144f6cbbd8b1cbeaea0caca40c2dcb478dd0a1b79e74ac326f99f7f9679aea8b4dabd09fdabd3171f58499be1
private theorem checked10 : rangeOK3 86 95 16 512 inv3 41 seed10 4=true := by decide +kernel
private theorem range10 : RangeCond3 86 95 41 45 := rangeOK3_sound checked10
private def seed11 : Nat := 0x4e36d2b75f7dbb901b86017d08e7c7f017076de84fdd1ef5b2b480c61b44dfbb44c6ace50c35da69cd2087266837b29014771834ccf8da328a05c43c6fb50e91
private theorem checked11 : rangeOK3 86 95 16 512 inv3 45 seed11 4=true := by decide +kernel
private theorem range11 : RangeCond3 86 95 45 49 := rangeOK3_sound checked11
private def seed12 : Nat := 0x3d03d65ac1f8121e393a8b1481b0b04ba7ca5d02de3875520bb00e3b55ab8457a531dc3565495b30b6ae3a8eb24637eed0d862462ec705dab2b10f108c70da41
private theorem checked12 : rangeOK3 86 95 16 512 inv3 49 seed12 4=true := by decide +kernel
private theorem range12 : RangeCond3 86 95 49 53 := rangeOK3_sound checked12
private def seed13 : Nat := 0x62ba843a026509b48572802304c2f8b1ebf2b222cd03db85c0ef35e772d5dede510d41edb23cf47bdc5452e551369864ec7472fdb4b9c405dc47b77e9fc22ef1
private theorem checked13 : rangeOK3 86 95 16 512 inv3 53 seed13 4=true := by decide +kernel
private theorem range13 : RangeCond3 86 95 53 57 := rangeOK3_sound checked13
private def seed14 : Nat := 0x503b310a3298f37a53d20194f9bce04e0c64f8b7bd000c310f061d1c242ee3258294b4f64ae44edec3829f0c5003d5a26e6040a128283825ff8f1b8c9fff3ca1
private theorem checked14 : rangeOK3 86 95 16 512 inv3 57 seed14 4=true := by decide +kernel
private theorem range14 : RangeCond3 86 95 57 61 := rangeOK3_sound checked14
private def seed15 : Nat := 0xc81a03c413966e7672d006572c2b6b10c41a87cfb3522c65bdd0ab06ab1d05f6fb4a86f98f259584549627e3b522d011cecb75bc756f1d233c0b3f8ccc3f3351
private theorem checked15 : rangeOK3 86 95 16 512 inv3 61 seed15 4=true := by decide +kernel
private theorem range15 : RangeCond3 86 95 61 65 := rangeOK3_sound checked15
private def seed16 : Nat := 0x6ac44593cdac861abf0c0cb8628546da47f3af80fbe491ee4b08e5aabfbdfce9c3e479c3df0076c8beac853bb3395194c357d85dfb20fa09ea9e29def90a4301
private theorem checked16 : rangeOK3 86 95 16 512 inv3 65 seed16 4=true := by decide +kernel
private theorem range16 : RangeCond3 86 95 65 69 := rangeOK3_sound checked16
private def seed17 : Nat := 0xabfc1a24971517c770f9d3e8fe0e4990eac3cc7035ad7d0f957835673e6aa44ebce3373b4e9adeb3774ad23cc952e166f8ee1f1d9acdd6d70937ae5816099bb1
private theorem checked17 : rangeOK3 86 95 16 512 inv3 69 seed17 4=true := by decide +kernel
private theorem range17 : RangeCond3 86 95 69 73 := rangeOK3_sound checked17
private def seed18 : Nat := 0xd5e058d10b58c1156cd9ff74a77b6f8687a39a3a46318c9b0e7cbe49f74a02074b05f7334cd2812b4d5318b80f20a0ceb40f94ed670c05d0163cbc9f1cb76d61
private theorem checked18 : rangeOK3 86 95 16 512 inv3 73 seed18 4=true := by decide +kernel
private theorem range18 : RangeCond3 86 95 73 77 := rangeOK3_sound checked18
private def seed19 : Nat := 0x810f69648e5cc0036cccf683053a69ac53d8eef0eabe3dc9067ff5b50fb1e6bdb83c1f7f0d97245c305cae21e094f22ecc7e9cb3eb261308e3d480bf980ee811
private theorem checked19 : rangeOK3 86 95 16 512 inv3 77 seed19 4=true := by decide +kernel
private theorem range19 : RangeCond3 86 95 77 81 := rangeOK3_sound checked19
private def seed20 : Nat := 0x509b0df1705ff5ba82ec682ddd4c92aff464a74baa677c05a46d095abaa9b3d61865e0c8adfeb498d782b9755b44358ecccbd5b00c627203452eded2f53c3bc1
private theorem checked20 : rangeOK3 86 95 16 512 inv3 81 seed20 4=true := by decide +kernel
private theorem range20 : RangeCond3 86 95 81 85 := rangeOK3_sound checked20
private def seed21 : Nat := 0x427d715f195ba57a2cd30b18dcb378a12d1d5d186d830f044667b5fef576dad4f5045253e328d4a940b1869bec1a1d8ad31ec83c0f169b43042f2f2cd4c9871
private theorem checked21 : rangeOK3 86 95 16 512 inv3 85 seed21 2=true := by decide +kernel
private theorem range21 : RangeCond3 86 95 85 87 := rangeOK3_sound checked21
theorem checked : AllTriples 86 95 := allTriples_of_range (((((((((((((((((((((range0.trans range1).trans range2).trans range3).trans range4).trans range5).trans range6).trans range7).trans range8).trans range9).trans range10).trans range11).trans range12).trans range13).trans range14).trans range15).trans range16).trans range17).trans range18).trans range19).trans range20).trans range21)
#print axioms checked
end CollatzConjecture.Rise170Data86_95


namespace CollatzConjecture.Rise170Data98_113
open Collatz.ThreeRise
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
private def inv3 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab
private def seed0 : Nat := 0x1
private theorem checked0 : rangeOK3 98 113 16 512 inv3 1 seed0 4=true := by decide +kernel
private theorem range0 : RangeCond3 98 113 1 5 := rangeOK3_sound checked0
private def seed1 : Nat := 0x6522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b0fcd6e9e06522c3f35ba781948b1
private theorem checked1 : rangeOK3 98 113 16 512 inv3 5 seed1 4=true := by decide +kernel
private theorem range1 : RangeCond3 98 113 5 9 := rangeOK3_sound checked1
private def seed2 : Nat := 0x3f49b4b1c49d2a91b1e2948112b098f3c987bec2dbac8022f5e4ebd3d4c47f333b30e3de21ca3b8ac9e1a4c65ea8a340cf4416518c6d685fd44ca1d937360a61
private theorem checked2 : rangeOK3 98 113 16 512 inv3 9 seed2 4=true := by decide +kernel
private theorem range2 : RangeCond3 98 113 9 13 := rangeOK3_sound checked2
private def seed3 : Nat := 0x4fcb2e7a4b1e628037ecac80036427d0711af5b68dc6148b7e4b847ddfdc7ffd78d45b4e981ef0eec01f3aec53576a4fcffdae1a4a6cceb87de15754dac17511
private theorem checked3 : rangeOK3 98 113 16 512 inv3 13 seed3 4=true := by decide +kernel
private theorem range3 : RangeCond3 98 113 13 17 := rangeOK3_sound checked3
private def seed4 : Nat := 0x95873fc89ef3bbaf68fc99d555600d222da4adb33dccb78ff1c1b8f1c064b29159fc4cfaa639455847e71a02eae7cb95874efbd413e1bd05702bde500f57b8c1
private theorem checked4 : rangeOK3 98 113 16 512 inv3 17 seed4 4=true := by decide +kernel
private theorem range4 : RangeCond3 98 113 17 21 := rangeOK3_sound checked4
private def seed5 : Nat := 0x66fb594801f65df8af1f901f140458a7ed99bc9d13b9d604f0058d58516337eed4dd305b96986927040c55a78acd221e4a5ca1223922644f14590910ca760571
private theorem checked5 : rangeOK3 98 113 16 512 inv3 21 seed5 4=true := by decide +kernel
private theorem range5 : RangeCond3 98 113 21 25 := rangeOK3_sound checked5
private def seed6 : Nat := 0xdb586fb8329795b40ecdd25f32d0a570b0c2b027dd7a649e15ed1b07694d13a74b51be3a05050ac797c0f141473e94f6e4793e09e76be1a229566ebaad2a8b21
private theorem checked6 : rangeOK3 98 113 16 512 inv3 25 seed6 4=true := by decide +kernel
private theorem range6 : RangeCond3 98 113 25 29 := rangeOK3_sound checked6
private def seed7 : Nat := 0xdcc833f278b92e1858ad352a42ff6a56b97da9ae51bf2401f3a0f3b11443526a5c958d690338f37db92ea100ce4fc8f33edebb3c2bf18786be23d51ebfc479d1
private theorem checked7 : rangeOK3 98 113 16 512 inv3 29 seed7 4=true := by decide +kernel
private theorem range7 : RangeCond3 98 113 29 33 := rangeOK3_sound checked7
private def seed8 : Nat := 0xff90b1a104a6a1c11737dde413ca43aee5d87708791ba4ca4bb2f986ed4985c21a6d4d99000a2f40c31389e390c4ef849551c31a06dd0e50ad039a55b6840181
private theorem checked8 : rangeOK3 98 113 16 512 inv3 33 seed8 4=true := by decide +kernel
private theorem range8 : RangeCond3 98 113 33 37 := rangeOK3_sound checked8
private def seed9 : Nat := 0x8b0e6da655640851656c25813c4b303e3567cee6d21676f904185540e029fe7da7d51a3df032b1922ea7bf54fb775e9c8043613935d029435dca50eaef4a5231
private theorem checked9 : rangeOK3 98 113 16 512 inv3 37 seed9 4=true := by decide +kernel
private theorem range9 : RangeCond3 98 113 37 41 := rangeOK3_sound checked9
private def seed10 : Nat := 0xbf58ac0536c85898b566788fd15642f74959c68144f6cbbd8b1cbeaea0caca40c2dcb478dd0a1b79e74ac326f99f7f9679aea8b4dabd09fdabd3171f58499be1
private theorem checked10 : rangeOK3 98 113 16 512 inv3 41 seed10 4=true := by decide +kernel
private theorem range10 : RangeCond3 98 113 41 45 := rangeOK3_sound checked10
private def seed11 : Nat := 0x4e36d2b75f7dbb901b86017d08e7c7f017076de84fdd1ef5b2b480c61b44dfbb44c6ace50c35da69cd2087266837b29014771834ccf8da328a05c43c6fb50e91
private theorem checked11 : rangeOK3 98 113 16 512 inv3 45 seed11 4=true := by decide +kernel
private theorem range11 : RangeCond3 98 113 45 49 := rangeOK3_sound checked11
private def seed12 : Nat := 0x3d03d65ac1f8121e393a8b1481b0b04ba7ca5d02de3875520bb00e3b55ab8457a531dc3565495b30b6ae3a8eb24637eed0d862462ec705dab2b10f108c70da41
private theorem checked12 : rangeOK3 98 113 16 512 inv3 49 seed12 4=true := by decide +kernel
private theorem range12 : RangeCond3 98 113 49 53 := rangeOK3_sound checked12
private def seed13 : Nat := 0x62ba843a026509b48572802304c2f8b1ebf2b222cd03db85c0ef35e772d5dede510d41edb23cf47bdc5452e551369864ec7472fdb4b9c405dc47b77e9fc22ef1
private theorem checked13 : rangeOK3 98 113 16 512 inv3 53 seed13 4=true := by decide +kernel
private theorem range13 : RangeCond3 98 113 53 57 := rangeOK3_sound checked13
private def seed14 : Nat := 0x503b310a3298f37a53d20194f9bce04e0c64f8b7bd000c310f061d1c242ee3258294b4f64ae44edec3829f0c5003d5a26e6040a128283825ff8f1b8c9fff3ca1
private theorem checked14 : rangeOK3 98 113 16 512 inv3 57 seed14 4=true := by decide +kernel
private theorem range14 : RangeCond3 98 113 57 61 := rangeOK3_sound checked14
private def seed15 : Nat := 0xc81a03c413966e7672d006572c2b6b10c41a87cfb3522c65bdd0ab06ab1d05f6fb4a86f98f259584549627e3b522d011cecb75bc756f1d233c0b3f8ccc3f3351
private theorem checked15 : rangeOK3 98 113 16 512 inv3 61 seed15 4=true := by decide +kernel
private theorem range15 : RangeCond3 98 113 61 65 := rangeOK3_sound checked15
private def seed16 : Nat := 0x6ac44593cdac861abf0c0cb8628546da47f3af80fbe491ee4b08e5aabfbdfce9c3e479c3df0076c8beac853bb3395194c357d85dfb20fa09ea9e29def90a4301
private theorem checked16 : rangeOK3 98 113 16 512 inv3 65 seed16 4=true := by decide +kernel
private theorem range16 : RangeCond3 98 113 65 69 := rangeOK3_sound checked16
private def seed17 : Nat := 0xabfc1a24971517c770f9d3e8fe0e4990eac3cc7035ad7d0f957835673e6aa44ebce3373b4e9adeb3774ad23cc952e166f8ee1f1d9acdd6d70937ae5816099bb1
private theorem checked17 : rangeOK3 98 113 16 512 inv3 69 seed17 4=true := by decide +kernel
private theorem range17 : RangeCond3 98 113 69 73 := rangeOK3_sound checked17
private def seed18 : Nat := 0xd5e058d10b58c1156cd9ff74a77b6f8687a39a3a46318c9b0e7cbe49f74a02074b05f7334cd2812b4d5318b80f20a0ceb40f94ed670c05d0163cbc9f1cb76d61
private theorem checked18 : rangeOK3 98 113 16 512 inv3 73 seed18 4=true := by decide +kernel
private theorem range18 : RangeCond3 98 113 73 77 := rangeOK3_sound checked18
private def seed19 : Nat := 0x810f69648e5cc0036cccf683053a69ac53d8eef0eabe3dc9067ff5b50fb1e6bdb83c1f7f0d97245c305cae21e094f22ecc7e9cb3eb261308e3d480bf980ee811
private theorem checked19 : rangeOK3 98 113 16 512 inv3 77 seed19 4=true := by decide +kernel
private theorem range19 : RangeCond3 98 113 77 81 := rangeOK3_sound checked19
private def seed20 : Nat := 0x509b0df1705ff5ba82ec682ddd4c92aff464a74baa677c05a46d095abaa9b3d61865e0c8adfeb498d782b9755b44358ecccbd5b00c627203452eded2f53c3bc1
private theorem checked20 : rangeOK3 98 113 16 512 inv3 81 seed20 4=true := by decide +kernel
private theorem range20 : RangeCond3 98 113 81 85 := rangeOK3_sound checked20
private def seed21 : Nat := 0x427d715f195ba57a2cd30b18dcb378a12d1d5d186d830f044667b5fef576dad4f5045253e328d4a940b1869bec1a1d8ad31ec83c0f169b43042f2f2cd4c9871
private theorem checked21 : rangeOK3 98 113 16 512 inv3 85 seed21 4=true := by decide +kernel
private theorem range21 : RangeCond3 98 113 85 89 := rangeOK3_sound checked21
private def seed22 : Nat := 0x4be7353928e89085d29a3ca689a6dac27ea6efad40dfe751fa860185ecd4d51b6c6f9bb7c4b7eec80826101a96e5f2321519e679b9b0cebcb1955ea757de2e21
private theorem checked22 : rangeOK3 98 113 16 512 inv3 89 seed22 4=true := by decide +kernel
private theorem range22 : RangeCond3 98 113 89 93 := rangeOK3_sound checked22
private def seed23 : Nat := 0x305830108215d5898da9690b8999c37da911dd0875bd3bbea4472f6d1c353209d1ee6a37ff44a422131045bacc22719b7b850f7cc3152551578695b636d02cd1
private theorem checked23 : rangeOK3 98 113 16 512 inv3 93 seed23 4=true := by decide +kernel
private theorem range23 : RangeCond3 98 113 93 97 := rangeOK3_sound checked23
private def seed24 : Nat := 0xc163106556f0779314b63d58a2e24b1ad5d7225570122380c5fa8ecec77598524b487968fcd499bae3ca78f5aa06bf083d9306831eda55cb469c8696caf2c481
private theorem checked24 : rangeOK3 98 113 16 512 inv3 97 seed24 2=true := by decide +kernel
private theorem range24 : RangeCond3 98 113 97 99 := rangeOK3_sound checked24
theorem checked : AllTriples 98 113 := allTriples_of_range ((((((((((((((((((((((((range0.trans range1).trans range2).trans range3).trans range4).trans range5).trans range6).trans range7).trans range8).trans range9).trans range10).trans range11).trans range12).trans range13).trans range14).trans range15).trans range16).trans range17).trans range18).trans range19).trans range20).trans range21).trans range22).trans range23).trans range24)
#print axioms checked
end CollatzConjecture.Rise170Data98_113


/-!
Three concrete table-input deletions from the existing 170 theorem.
The numerical certificates use the already accepted Alick/Marshall inverse
cylinder and bit-parallel checker, imported unchanged. The134/144 proof is
an existing native theorem, reused rather than re-proved as new mathematics.
The98/113 row was already completely proved locally by C6 (ThreeRise98Final,
findings n-a3553a9d73; PDF4c0602e2c0a03ae3e7759360d1802d0d). It is reused
here as a prior result, not a new discovery. None of these published table
values is a claimed literature improvement. The86/95 certificate also
gives the selected82/95 entry by monotonicity.
This module does not remove Growth, finite convergence or the other rows.
-/
namespace CollatzConjecture.Rise170TableDischarge
open Finset HeavyCyclic ActualTrueTrough

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a ∈ w,0<a) (hd : 0<cycleDenominator w)
variable (hi : (cycleRoot w).den=1)
include ha hd hi

theorem row82 (s : Fin (heavy w).card) (j : ℕ)
    (hh : height w s j ≤ 82) :
    (∑ i ∈ range 3,rise w s (j+i)) ≤ 95 :=
  MarshallThreeRiseActual.actual_of_allTriples
    Rise170Data86_95.checked w ha hd hi s j (hh.trans (by norm_num))

theorem row98 (s : Fin (heavy w).card) (j : ℕ)
    (hh : height w s j ≤ 98) :
    (∑ i ∈ range 3,rise w s (j+i)) ≤ 113 :=
  MarshallThreeRiseActual.actual_of_allTriples
    Rise170Data98_113.checked w ha hd hi s j hh

/-- Already proved by the existing Native134 authors; only its170 use is new. -/
theorem row134 (s : Fin (heavy w).card) (j : ℕ)
    (hh : height w s j ≤ 134) :
    (∑ i ∈ range 3,rise w s (j+i)) ≤ 144 :=
  Native134Actual.actual w ha hd hi s j hh

omit ha hd hi in
def newProved : List Paper206Prefix.Row := [(3,82,95),(3,98,113),(3,134,144)]

omit ha hd hi in
def proved : List Paper206Prefix.Row := newProved ++ Paper206Rise570.proved

omit ha hd hi in
def RemainingRows : Prop :=
  ∀ R ∈ Paper206Prefix.grid206,R ∉ proved →
    ∀ (s : Fin (heavy w).card) (j : ℕ),height w s j ≤ R.2.1 →
      (∑ i ∈ range R.1,rise w s (j+i)) ≤ R.2.2

theorem proved_rows :
    ∀ R ∈ newProved,∀ (s : Fin (heavy w).card) (j : ℕ),
      height w s j ≤ R.2.1 →
      (∑ i ∈ range R.1,rise w s (j+i)) ≤ R.2.2 := by
  intro R hR s j hh
  simp only [newProved,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact row82 w ha hd hi s j hh
  · exact row98 w ha hd hi s j hh
  · exact row134 w ha hd hi s j hh

theorem old_remaining_of_remaining (remaining : RemainingRows w) :
    Paper206Rise570.RemainingRows w := by
  intro R hR hold s j hh
  by_cases hnew : R ∈ newProved
  · exact proved_rows w ha hd hi R hnew s j hh
  · apply remaining R hR ?_ s j hh
    intro hm
    have hm' : R ∈ newProved ∨ R ∈ Paper206Rise570.proved := by
      simpa only [proved,List.mem_append] using hm
    exact hm'.elim hnew hold

/-- The existing170 result with115, rather than118, raw row inputs. -/
theorem at_least_170
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (hne : cycleRoot w≠1) (growth : Paper206Prefix.Growth w)
    (remaining : RemainingRows w) :
    170 ≤ w.countP (fun a => decide (2≤a)) :=
  Paper206Rise570.at_least_170 verified w ha hd hi hne growth
    (old_remaining_of_remaining w ha hd hi remaining)

omit ha hd hi in
theorem remaining_row_count :
    (Paper206Prefix.grid206.filter fun r => decide (r ∉ proved)).length=115 := by
  decide

#print axioms row82
#print axioms row98
#print axioms row134
#print axioms at_least_170
#print axioms remaining_row_count
end CollatzConjecture.Rise170TableDischarge
