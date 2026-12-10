import Collatz.Community.Ledger.TriplingEightCommonPackedCover
namespace CollatzConjecture.TriplingEightCommonIntervalData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def tn2 : NCover := tree 0x6196719671967
theorem cn2 : gSafe mask 38 38 tn2 831 6912=true := by decide +kernel
noncomputable def tn5 : NCover := tree 0x5551f1b47c7d07c9c005c7c8c7cad1f171f1347ccc7cbd47cdd1f371f3b1f3f46ffd1c071c03
theorem cn5 : gSafe mask 38 38 tn5 4287 41472=true := by decide +kernel
noncomputable def tn6 : NCover := tree 0x546ffd1c031c0751f3f51f3b1f371f37547c4c7c5d1f1b51f2b07c9c005c7c8c7c7d1f2f1f33
theorem cn6 : gSafe mask 38 38 tn6 18111 41472=true := by decide +kernel
noncomputable def tn7 : NCover := tree 0x1a4a99d4701c700c6ffe946ffd1c031c072a672a73951c071c031bff2a674a9bd4700c701c6ffd46ffd1c071c032a674a99d1bff4700c701ca9ad2a6746ffd1c071c0354701c700c6ffca99d2a6751c031c071bff
theorem cn7 : gSafe mask 38 38 tn7 31935 41472=true := by decide +kernel
noncomputable def tn9 : NCover := tree 0x152a6362a5f2a5b2a5755198f198b1987199319971983
theorem cn9 : gSafe mask 38 38 tn9 11199 41472=true := by decide +kernel
noncomputable def tn12 : NCover := tree 0x18ae7d2d138b43e9519935198b198f19871997554b42d5a7b52d034b3fcb3ecb3dd52cf34414704ff5a4345c5700035a7f1692c005c666d554b31cb30cb2fc2cbb0017199b2cb72cb35754d2cab52ca75a832c9b25b31b2f15f1c005c666d1b175555a6b2c8b0b21c005c005cb20d555a67569bcb1ccb1bd5a6352c674b18d69cd2c5b54b15d9e3cb13cb12d69dd697c2c0f2c0b2c07496fc970cb00c3b0c2bff042f216b8afecafde2bf32bef2beb2be72be3
theorem cn12 : gSafe mask 38 38 tn12 25023 248832=true := by decide +kernel
noncomputable def tn13 : NCover := tree 0x42d170017199b
theorem cn13 : gSafe mask 38 38 tn13 107967 248832=true := by decide +kernel
noncomputable def tn14 : NCover := tree 0x12d1b
theorem cn14 : gSafe mask 38 38 tn14 190911 248832=true := by decide +kernel
noncomputable def tn15 : NCover := tree 0x11983
theorem cn15 : gSafe mask 38 38 tn15 66495 82944=true := by decide +kernel
noncomputable def tn17 : NCover := tree 0x11983
theorem cn17 : gSafe mask 38 38 tn17 38847 82944=true := by decide +kernel
noncomputable def tn19 : NCover := tree 0x1465fd19a754577f001759b7568fd695d559b1d63bf5a535a4f66c327434875d59bb21cf
theorem cn19 : gSafe mask 38 38 tn19 80319 165888=true := by decide +kernel
noncomputable def tn21 : NCover := tree 0x68cced519935198f198b19871997563bb2c9746c5d4970c96fd63bb0b03cb02cb01cc85e8ccde32835199754663c662c661c664d46c5d42c0f2c0b2c07003bc005d6b9d25c325bf4b25c00ef00175ae754b25d743d525c325bf5743c2c0f2c0b2c071b174665d19935198b198f19876503326f3267332b
theorem cn21 : gSafe mask 38 38 tn21 163263 497664=true := by decide +kernel
noncomputable def tn22 : NCover := tree 0x1333f
theorem cn22 : gSafe mask 38 38 tn22 329151 497664=true := by decide +kernel
noncomputable def tn26 : NCover := tree 0x56864fe92d432657193f193f193f193f193f193f193f6193f193f864fc64fe864fc64fd2d3b1a17193f193f64999c64fc64fc64fd864fc64fd265f2d3fa864fc64fe2b9f8ae7cae7cae7cae7cb46c64fea193f193f864fc64fe2e038b80cb80cb80cb80c64fc64fc64fc64fc64fe193fa193f193f864fd26532d37193f193f193f193f
theorem cn26 : gSafe mask 38 38 tn26 2559 13824=true := by decide +kernel
noncomputable def tn28 : NCover := tree 0x655519cf2d334672d827a72d27279f09e9cb49c9e7e09e9cb49c9e7c2d2f00172d2b09e9cb49c9e7c672d19e34676d19db19df4679d419f3001719ef19eb51a0751a0f1a0b1a0b419ff001719fb19f719af194b4652da2d1b8b46cb46cb46cb46e2d1b2d1b8b46e2d1b8b46cb46e2d232d1b2d1b2d1b2d1b2d1b19af92d1f194b4652e2d1f2d1f8af9cb47cb47e4b47c652d194b2d1f8ae7cae7d2d1f194b
theorem cn28 : gSafe mask 38 38 tn28 9471 41472=true := by decide +kernel
noncomputable def tn29 : NCover := tree 0x5194b466bd519e3519df19db19db54b81c773c673d19cb427a727a3279f19cb4679d419f3001719ef19eb519f7067fc005c67ed4682d1a0b1a0f1a07
theorem cn29 : gSafe mask 38 38 tn29 23295 41472=true := by decide +kernel
noncomputable def tn31 : NCover := tree 0x18652c652e194b194b194b
theorem cn31 : gSafe mask 38 38 tn31 37119 82944=true := by decide +kernel
noncomputable def tn33 : NCover := tree 0x1466bd55067fc005c67ec67dd51a0f1a0b1a0b1a07419f3001719ef19eb19e78ad8e2b632b638ad8e2b632b632b672b632b63
theorem cn33 : gSafe mask 38 38 tn33 78591 248832=true := by decide +kernel
noncomputable def tn34 : NCover := tree 0x62b578ad5cad5e2b578ad5e2b572b578ad5cad6cad5cad5cad5ea2b572b57a2b572b5f2b572b572b572b572b572b572b57
theorem cn34 : gSafe mask 38 38 tn34 161535 248832=true := by decide +kernel
noncomputable def tn35 : NCover := tree 0x519af4ad8d19e7a2b772b778adde8addcadde8ae1caddcaddcaddcaddcaddcaddcadde2b772b778addcadde2b772b77a2b77a2b772b778addcaddea2b772b77a4ae0d19eb0adfc005c67bcadecadecadecadecaddcaddcaddcaddcaddcaddcaddcaddcaddc2b732b6f2b6b
theorem cn35 : gSafe mask 38 38 tn35 244479 248832=true := by decide +kernel
noncomputable def tn37 : NCover := tree 0x6196319631963
theorem cn37 : gSafe mask 38 38 tn37 6015 13824=true := by decide +kernel
noncomputable def tn43 : NCover := tree 0x58b84e8b83cb8be2e2b2e272e232e1f2e1b2e178b85cb84e2e0ba2e0b2e0b2e0b2e0f2e0b2e0b
theorem cn43 : gSafe mask 38 38 tn43 12927 1492992=true := by decide +kernel
noncomputable def tn48 : NCover := tree 0x167d3
theorem cn48 : gSafe mask 38 38 tn48 510591 80621568=true := by decide +kernel
noncomputable def tn49 : NCover := tree 0x12e37
theorem cn49 : gSafe mask 38 38 tn49 27384447 80621568=true := by decide +kernel
noncomputable def tn51 : NCover := tree 0x15489ac89bd50786c13fc785d1e134783d1e071e0b1e030786c000c785d46a9d41dff22771df7227b5549fbc27eb27e727e3527f327f727f349f7c9f6c932c934d41dff1d2b1df752dbf077fc89dc77dc1dff22771df7552dc74b92d2e474b90d2e3f2e3b077fcb70c77dcb72d41dff22771df7568dd280f28132dcf
theorem cn51 : gSafe mask 38 38 tn51 54258303 161243136=true := by decide +kernel
noncomputable def tn52 : NCover := tree 0x154b7be8ba5cba4cba3cba2e2e875478ec78fd0482c0f6c78dd1e331e2f550b9fcb02cb9ecb9dd2e57542e6300172e5f0b9bcb9acb99cb9ccb96caa4caa2e2e835478fc78ed0482c0f6c78dd1e2f1e334aa2d2a9350b9fcb02cb9ecb9dd52e7342e6f2e6b2e670b98c005cb97cb96cb95cb94d2df31ebf1ec3
theorem cn52 : gSafe mask 38 38 tn52 134879871 161243136=true := by decide +kernel
noncomputable def tn53 : NCover := tree 0x42e9b00170017
theorem cn53 : gSafe mask 38 38 tn53 9468543 26873856=true := by decide +kernel
noncomputable def tn54 : NCover := tree 0x12e9f
theorem cn54 : gSafe mask 38 38 tn54 18426495 26873856=true := by decide +kernel
noncomputable def tn59 : NCover := tree 0x5228b548a4d2297229b228f48a7d48a9d22ab22af22a3
theorem cn59 : gSafe mask 38 38 tn59 4989567 143327232=true := by decide +kernel
noncomputable def tn61 : NCover := tree 0x12283
theorem cn61 : gSafe mask 38 38 tn61 76653183 286654464=true := by decide +kernel
noncomputable def tn63 : NCover := tree 0x15a39d51708d5e4da3ada38d685d68b355a30d5a31d5687d5a33d764d56a4d5a9768d75a34d55a9f56a8d6ddd6dcd6a6da32d5670da36d686d5d8f5688da37d5a2ed5765d68bf5a2759bf68b7
theorem cn63 : gSafe mask 38 38 tn63 219980415 573308928=true := by decide +kernel
noncomputable def tn64 : NCover := tree 0x5555a28d766d5d035a29d1709c000da3bd5a2b68ab56873568775d9f555556dfda22da08da21da20d681b5681f688f5b7b687f5a02d5680f5a26d5672da04d1707d5e4da3ada27d689745c1b579368eb55da359c768176893687b5d07686f686b68af2af7
theorem cn64 : gSafe mask 38 38 tn64 506634879 573308928=true := by decide +kernel
noncomputable def tn65 : NCover := tree 0x52d9f225b
theorem cn65 : gSafe mask 38 38 tn65 40821375 71663616=true := by decide +kernel
noncomputable def tn68 : NCover := tree 0x5223b223f
theorem cn68 : gSafe mask 38 38 tn68 58737279 71663616=true := by decide +kernel
noncomputable def tn69 : NCover := tree 0x182e9b001700172e9f99f4cb8dd500fcc005cbafd4a09d4abad2aeb2ae74baed2eb72eb32adf554ab1d4ab4cab3cab2cab5d4ab0d2abf2abb2ab72adb2823523c74a05d281f281b23cf
theorem cn69 : gSafe mask 38 38 tn69 13947519 17915904=true := by decide +kernel
noncomputable def tn72 : NCover := tree 0x68bb6e0bb5c005c005d54ab6d4ab5d2ac752ad32acf68635685f2ac32ab72823403f30017685b4ab7d52ebb4baccbadd2aeb4abacab9ca09d55a15ca06ca05c8f1c8f3c2ecf001700172ecb2ec72ec3
theorem cn72 : gSafe mask 38 38 tn72 2003583 17915904=true := by decide +kernel
noncomputable def tn75 : NCover := tree 0x5223b223f
theorem cn75 : gSafe mask 38 38 tn75 10961535 71663616=true := by decide +kernel
noncomputable def tn81 : NCover := tree 0x155a2cd555a2fd689d765d66fda2eda2dd55a2368df5d8f5a30d5686d68db59c35a31d68cb5687d568d356a6d5b7356a7d5b775aa3568d75a975a935a33d764d5a1745c23579368eb68e368e7
theorem cn81 : gSafe mask 38 38 tn81 28877439 573308928=true := by decide +kernel
noncomputable def tn82 : NCover := tree 0x52af75686b5568a755a2b68ab1709c000da3bd740d68a35d9b5a1bd687355d075a1ed5a1fd5a20d5a08d5b7f688b688755b7b5a23da07da06d5a24d51706d5e4da3ad68175671d768da25d680f545c1f579368eb689f5a04d672da26da02d68775d9f68af
theorem cn82 : gSafe mask 38 38 tn82 315531903 573308928=true := by decide +kernel
noncomputable def tn83 : NCover := tree 0x12283
theorem cn83 : gSafe mask 38 38 tn83 172204671 286654464=true := by decide +kernel
noncomputable def tn84 : NCover := tree 0x5228b5229f48a8d48abc8aac8a9d228f48a4d229b2297
theorem cn84 : gSafe mask 38 38 tn84 100541055 143327232=true := by decide +kernel
noncomputable def tn85 : NCover := tree 0x5225b2d9f
theorem cn85 : gSafe mask 38 38 tn85 64709247 71663616=true := by decide +kernel
noncomputable def tn86 : NCover := tree 0x68bb2e0bb3c005c005d55a09c7afd682b551e2f1e33683b478fc78ed554b9cd683f68432e5b2e574b9dd51803c3ddd673d6aad6a9c600b0f7759cf6833682f1ec355568eda13c1dff5c13683752dcb54b92d2e474b90d2e3b5b832dc7077fcb70da0dd55a374a04ca03ca02cb73d1aa7524d3549f7c9f6d49fbda14d27f35cff24cb489eda12d41e1b000368475a13489bc89ac2ed7001700172edb2ec32ec7
theorem cn86 : gSafe mask 38 38 tn86 6482559 8957952=true := by decide +kernel
noncomputable def tn90 : NCover := tree 0x42edf00170017
theorem cn90 : gSafe mask 38 38 tn90 3496575 80621568=true := by decide +kernel
noncomputable def tn93 : NCover := tree 0x12ee3
theorem cn93 : gSafe mask 38 38 tn93 30370431 725594112=true := by decide +kernel
noncomputable def tn95 : NCover := tree 0x147b0d6551e331e2f0482c0f6c78dd1e3f1e3b5552e7342e6300172e5f0b9bcb9acb99cb96cb95d2e770b9fcb02cb9ecaa4caa2c2ee7042f216b5478ec78fd478bc78cc120b03db1e374aa2d50b9fcb02cb9ecb9dd4b96d2e7342e6f2e6b2e670b98c005cb97cb95caa4cb7bd1ebf2df3
theorem cn95 : gSafe mask 38 38 tn95 272235135 1451188224=true := by decide +kernel
noncomputable def tn97 : NCover := tree 0x42ee7042f216b
theorem cn97 : gSafe mask 38 38 tn97 997829247 4353564672=true := by decide +kernel
noncomputable def tn98 : NCover := tree 0x1554b72d4b71d4b91d4b8fcb8ecb90cb92c1dff2dc31df75568dd2813280f077fc89dc77dcb73d077fc74ac77dd077fc89dc77dd2dbf077fc89dc77dd55549fcc9fdc9fcd27ef09fac9f9c9f8d27df27db24cb24d341dff22771df7227b1aa75554781c782c783c784c1e1b04ff1e171e030786c000c785d226b226f
theorem cn98 : gSafe mask 38 38 tn98 2449017471 4353564672=true := by decide +kernel
noncomputable def tn99 : NCover := tree 0x1541e1b00031e174780d4784d4782c781c783c1e1b04ff1e17489bc89ad46a9d489ec1dff22771df7524cb5427eb27e727e327ef527f727f327f349f6c9f7c934d52dcf41dff22771df7568dd280f28134b72d077fcb70c77dd2dc74b92d2e474b90d2e3f2e3b54b6fc1dff22771df7077fc89dc77dc1dff1d2b1df7
theorem cn99 : gSafe mask 38 38 tn99 3900205695 4353564672=true := by decide +kernel
noncomputable def tn100 : NCover := tree 0x12eeb
theorem cn100 : gSafe mask 38 38 tn100 514099839 725594112=true := by decide +kernel
noncomputable def tn101 : NCover := tree 0x12eef
theorem cn101 : gSafe mask 38 38 tn101 110991999 241864704=true := by decide +kernel
noncomputable def tn102 : NCover := tree 0x12ef3
theorem cn102 : gSafe mask 38 38 tn102 191613567 241864704=true := by decide +kernel
noncomputable def tn103 : NCover := tree 0x42ef700170017
theorem cn103 : gSafe mask 38 38 tn103 57244287 80621568=true := by decide +kernel
noncomputable def tn107 : NCover := tree 0x5225b2d9f
theorem cn107 : gSafe mask 38 38 tn107 16933503 214990848=true := by decide +kernel
noncomputable def tn111 : NCover := tree 0x555686f5a1cd5741d687b5680b555681359cb45c1f579368eb689f689b680f5a25d5a05d59c75da31706d5e4da3ada24d55a21d68235a22d6dfda20d56ded688f681f681b687f5767da1dd545c27000368ef568ada2ada29d740d5d9b68a3686b68af2af7
theorem cn111 : gSafe mask 38 38 tn111 124428927 1719926784=true := by decide +kernel
noncomputable def tn112 : NCover := tree 0x15a39d568e31708d5e4da3ad685d568b75a2ed59bf568bf5a275d9755a37d688d763d55a32d5a1f5556dcd5a9f56ddd6a8d6a6da34d5a35d6a5d6a4d5d9368cf68c7559c368db5a1b68c368b3
theorem cn112 : gSafe mask 38 38 tn112 984392319 1719926784=true := by decide +kernel
noncomputable def tn113 : NCover := tree 0x12283
theorem cn113 : gSafe mask 38 38 tn113 554410623 859963392=true := by decide +kernel
noncomputable def tn114 : NCover := tree 0x55228f48a4d229b229748a7d48a9d22ab22af22a3228b
theorem cn114 : gSafe mask 38 38 tn114 339419775 429981696=true := by decide +kernel
noncomputable def tn117 : NCover := tree 0x5223f223b
theorem cn117 : gSafe mask 38 38 tn117 178176639 214990848=true := by decide +kernel
noncomputable def tn118 : NCover := tree 0x1a2eef2ef38bb8d500fcc005cbafd552eb72eb32ebb4abad2ae72aeb28272adf552ad74ab1d2acb4ab4cab3d2ab74ab0d2abf2abb2adb2823523c75281b281f281723cf2eeb0bbdc005c005c2edf00170017
theorem cn118 : gSafe mask 38 38 tn118 43807359 53747712=true := by decide +kernel
noncomputable def tn119 : NCover := tree 0x158f7
theorem cn119 : gSafe mask 38 38 tn119 7975551 13436928=true := by decide +kernel
noncomputable def tn120 : NCover := tree 0x68bc1e2f072f072f072f072f032f03
theorem cn120 : gSafe mask 38 38 tn120 12454527 13436928=true := by decide +kernel
noncomputable def tn121 : NCover := tree 0x42f0f1a3f2f0b
theorem cn121 : gSafe mask 38 38 tn121 1008255 1492992=true := by decide +kernel
noncomputable def tn123 : NCover := tree 0x42f0f1a3f2f0b
theorem cn123 : gSafe mask 38 38 tn123 261759 1492992=true := by decide +kernel
noncomputable def tn124 : NCover := tree 0x1551a9351a871a8b1a8f1a971957a2e0b8b82e2e0b2e0b2e0b2f132e0b2e172e13
theorem cn124 : gSafe mask 38 38 tn124 759423 1492992=true := by decide +kernel
noncomputable def tn127 : NCover := tree 0x158f7
theorem cn127 : gSafe mask 38 38 tn127 1257087 13436928=true := by decide +kernel
noncomputable def tn128 : NCover := tree 0x62f038bc5cbc5e2f172f172f172f03
theorem cn128 : gSafe mask 38 38 tn128 5736063 13436928=true := by decide +kernel
noncomputable def tn131 : NCover := tree 0x12ef3
theorem cn131 : gSafe mask 38 38 tn131 10215039 120932352=true := by decide +kernel
noncomputable def tn132 : NCover := tree 0x12eef
theorem cn132 : gSafe mask 38 38 tn132 50525823 120932352=true := by decide +kernel
noncomputable def tn135 : NCover := tree 0x14655d1a9746a4c0c7b00175a8f
theorem cn135 : gSafe mask 38 38 tn135 90836607 725594112=true := by decide +kernel
noncomputable def tn138 : NCover := tree 0x11a9b
theorem cn138 : gSafe mask 38 38 tn138 453633663 2902376448=true := by decide +kernel
noncomputable def tn141 : NCover := tree 0x522d3522cb22cf22cb
theorem cn141 : gSafe mask 38 38 tn141 1904821887 11609505792=true := by decide +kernel
noncomputable def tn143 : NCover := tree 0x154ad2cad1d1be3457cf00171bdb1bd752b2b2b27431cb0e8731c752b3f59f0d4c6ed55316b690331b3531af5a41d31a34c67cc66d9f1d4c5acc59cc58d4c57d4c56d4c55c57d7001768fb50082c005cc4dcc4cd68f70c47c005c005d50c3bcc3acc39da3fc30ef30eb30e759f2cbcfcbced68f32f272b3b
theorem cn143 : gSafe mask 38 38 tn143 7709574783 34828517376=true := by decide +kernel
noncomputable def tn144 : NCover := tree 0x154ac9cacad559f0d5a3ccbc9d555457d7001768fb3157568f70c47c005c005d31330082c005cc4dcc56d59f2cbcfd0c3bcc3acc39d0c3bcc3acc39da3fcc57cbced4c58d3167316b531b34c5ada40d67c74c6bd5319f319b31a3690731bb2b3f2b3b0c72c3a1cc71d515f3c005c6f6c6f5c6f8d2b4b2b47
theorem cn144 : gSafe mask 38 38 tn144 19319080575 34828517376=true := by decide +kernel
noncomputable def tn145 : NCover := tree 0x42ee7042f216b
theorem cn145 : gSafe mask 38 38 tn145 30928586367 34828517376=true := by decide +kernel
noncomputable def tn146 : NCover := tree 0x155285b41a3705ab27e367cf4a17ca18d1bbf1bbb1bc3
theorem cn146 : gSafe mask 38 38 tn146 4807198335 5804752896=true := by decide +kernel
noncomputable def tn147 : NCover := tree 0x548b1cac6d5a8b550a1eca26ca1cca25d4287b28772873287f5a2f5b6f1d03
theorem cn147 : gSafe mask 38 38 tn147 1179227775 1451188224=true := by decide +kernel
noncomputable def tn148 : NCover := tree 0x12ee3
theorem cn148 : gSafe mask 38 38 tn148 211768959 362797056=true := by decide +kernel
noncomputable def tn149 : NCover := tree 0x12eeb
theorem cn149 : gSafe mask 38 38 tn149 332701311 362797056=true := by decide +kernel
noncomputable def tn150 : NCover := tree 0x42edf00170017
theorem cn150 : gSafe mask 38 38 tn150 23651967 40310784=true := by decide +kernel
noncomputable def tn151 : NCover := tree 0x42ef700170017
theorem cn151 : gSafe mask 38 38 tn151 37088895 40310784=true := by decide +kernel
noncomputable def tn153 : NCover := tree 0x42e9b00170017
theorem cn153 : gSafe mask 38 38 tn153 2750079 13436928=true := by decide +kernel
noncomputable def tn155 : NCover := tree 0x12e37
theorem cn155 : gSafe mask 38 38 tn155 7229055 40310784=true := by decide +kernel
noncomputable def tn156 : NCover := tree 0x167d3
theorem cn156 : gSafe mask 38 38 tn156 20665983 40310784=true := by decide +kernel
noncomputable def tn158 : NCover := tree 0x151a9746a4c0c7b00175a8f1957
theorem cn158 : gSafe mask 38 38 tn158 34102911 80621568=true := by decide +kernel
noncomputable def tn160 : NCover := tree 0x5556dbd4a25c287b289b2873568bd287f0a1eca1dca1cc740d6a2d22c72b1b
theorem cn160 : gSafe mask 38 38 tn160 74413695 161243136=true := by decide +kernel
noncomputable def tn162 : NCover := tree 0x11a9b
theorem cn162 : gSafe mask 38 38 tn162 155035263 322486272=true := by decide +kernel
noncomputable def tn164 : NCover := tree 0x1552863285f4a16d67cf068dc16ac9f8d1bbb1bbf1bc3
theorem cn164 : gSafe mask 38 38 tn164 316278399 644972544=true := by decide +kernel
noncomputable def tn167 : NCover := tree 0x12e8b
theorem cn167 : gSafe mask 38 38 tn167 638764671 3869835264=true := by decide +kernel
noncomputable def tn168 : NCover := tree 0x62e972e932e8f
theorem cn168 : gSafe mask 38 38 tn168 1928709759 3869835264=true := by decide +kernel
noncomputable def tn171 : NCover := tree 0x1551bd715f3c005c6f6c6f8d2b4b2b4754aced59f0d5559f1d5a41d4c67cc66cc68cc6bd5a40cc5acc6cd31634c5acc59d4c74cc57cbcecc6ed2f2768f32b3f0c72c3a1cc71d2b2b2b27
theorem cn171 : gSafe mask 38 38 tn171 3218654847 34828517376=true := by decide +kernel
noncomputable def tn173 : NCover := tree 0x654ac9cacad554bc9da3cd31bb5531b35a40cc5ad67c7569074c68d319f319b31af53167316b31635315f31d32f3b67c32b3f2b3b0c72c3a1cc71d51bd715f3c005c6f6c6f8d2b4b2b4767f35431cb0e8731c74aced59f0d5a3ccbc9d54c74cc57cbced4c58d316b316754c5ada40cc6cd4c6bd5319f319b31a3690767c731bb2b3f4ac9cacad4ad1cad2d457cf00171bdb1bd71be3
theorem cn173 : gSafe mask 38 38 tn173 14828160639 104485552128=true := by decide +kernel
noncomputable def tn174 : NCover := tree 0x658ef554acfd568f32f2755531af531a34c67cc66da41d9f1d31b35a40cc5ad31634c59cc5ad4c74cc57cbcecc6ed9f0cacec31cb0e8731c74acacac9d4ad2cad1d1be3457cf00171bdb1bd75d0b
theorem cn174 : gSafe mask 38 38 tn174 49656678015 104485552128=true := by decide +kernel
noncomputable def tn175 : NCover := tree 0x167bf
theorem cn175 : gSafe mask 38 38 tn175 84485195391 104485552128=true := by decide +kernel
noncomputable def tn176 : NCover := tree 0x167fb
theorem cn176 : gSafe mask 38 38 tn176 26437666431 34828517376=true := by decide +kernel
noncomputable def tn177 : NCover := tree 0x12e87
theorem cn177 : gSafe mask 38 38 tn177 7088490111 11609505792=true := by decide +kernel
noncomputable def tn178 : NCover := tree 0x62e8367b72e53
theorem cn178 : gSafe mask 38 38 tn178 10958325375 11609505792=true := by decide +kernel
noncomputable def tn179 : NCover := tree 0x548b2d22cb22cf22d3
theorem cn179 : gSafe mask 38 38 tn179 1283737215 1289945088=true := by decide +kernel
noncomputable def tn180 : NCover := tree 0x12e9f
theorem cn180 : gSafe mask 38 38 tn180 11708031 13436928=true := by decide +kernel
noncomputable def tn183 : NCover := tree 0x12edb
theorem cn183 : gSafe mask 38 38 tn183 4243071 40310784=true := by decide +kernel
noncomputable def tn184 : NCover := tree 0x12ecb
theorem cn184 : gSafe mask 38 38 tn184 17679999 40310784=true := by decide +kernel
noncomputable def tn186 : NCover := tree 0x42ecf00170017
theorem cn186 : gSafe mask 38 38 tn186 31116927 120932352=true := by decide +kernel
noncomputable def tn190 : NCover := tree 0x11a9b
theorem cn190 : gSafe mask 38 38 tn190 71427711 967458816=true := by decide +kernel
noncomputable def tn192 : NCover := tree 0x155285b41a3705ab27e367cf4a18ca17d1bbb1bbf1bc3
theorem cn192 : gSafe mask 38 38 tn192 555157119 1934917632=true := by decide +kernel
noncomputable def tn194 : NCover := tree 0x522d3522cf22cb22cb
theorem cn194 : gSafe mask 38 38 tn194 1522615935 3869835264=true := by decide +kernel
noncomputable def tn196 : NCover := tree 0x42f0f5c5b67bb
theorem cn196 : gSafe mask 38 38 tn196 3457533567 11609505792=true := by decide +kernel
noncomputable def tn197 : NCover := tree 0x667b354ac9cacad4aced2b3f5555316b690331b3531af5a41d4c67cc66cc68d9f1d4c5acc59cc58d4c57d4c56d457d7001768fb3157568f70c47c005c005d31330082c005cc4dd568ff0c3bcc3acc39c30ef30eb30e759f2cbcfcbcecc6ed2f2768f367c30c72c3a1cc71d51bd715f3c005c6f6c6f8d2b4b2b4758f3
theorem cn197 : gSafe mask 38 38 tn197 7327368831 11609505792=true := by decide +kernel
noncomputable def tn198 : NCover := tree 0x154acacac9d4aced2b3f59f0d5a3ccbc9d31bb55316b31673163531b34c5ada40d54c68d319f319b690731af67c75559f2cbcfd430ef30eb30e768ff0c3bcc3acc39d54c4cc020b001731375a3dc311f001700174c55c57d7001768fb315b315f2f3b0c72c3a1cc71d4ad1cad2d1be3457cf00171bdb1bd7
theorem cn198 : gSafe mask 38 38 tn198 11197204095 11609505792=true := by decide +kernel
noncomputable def tn199 : NCover := tree 0x556a2d56dbd4287b289b28732897568bd287f0a1eca1dca1cc740d22c72b1b
theorem cn199 : gSafe mask 38 38 tn199 313292415 483729408=true := by decide +kernel
noncomputable def tn200 : NCover := tree 0x14655d40c7b00175a8f1a931a97
theorem cn200 : gSafe mask 38 38 tn200 192360063 241864704=true := by decide +kernel
noncomputable def tn201 : NCover := tree 0x42ed700170017
theorem cn201 : gSafe mask 38 38 tn201 111738495 120932352=true := by decide +kernel
noncomputable def tn202 : NCover := tree 0x4549f00170017
theorem cn202 : gSafe mask 38 38 tn202 8722047 13436928=true := by decide +kernel
noncomputable def tn203 : NCover := tree 0x12ec7
theorem cn203 : gSafe mask 38 38 tn203 13201023 13436928=true := by decide +kernel
noncomputable def tn204 : NCover := tree 0x155531ff1aa731ff4c7fd226b226f98c83cc80e320f320f320b1ec332038c80e32038c80cc81cc80cc80cc80d548f1d28174a06ca07c8f3cc7fd54896cabfc897cc7fd54ac2d2b0f4ac3cac4cc7fd224731ff488ec88fd4655d1a9746a4d46a2c6a1c6a3d58c7ecc7ce31f731f331efa31df31eb31e731e331df1a9b31ff
theorem cn204 : gSafe mask 38 38 tn204 95871 248832=true := by decide +kernel
noncomputable def tn207 : NCover := tree 0x55321719574c85e32178c85cc85cc88cc85d632178c85cc85cc87e321f321732174c85d23cf4c85c8f1da321b321732178c85cc86cc85cc85e32178c85cc84cc85e321732173213
theorem cn207 : gSafe mask 38 38 tn207 178815 2239488=true := by decide +kernel
noncomputable def tn208 : NCover := tree 0x56a323b323b3237323b323b323b32378c8ce322f8c8ccc8bcc8bcc8bcc8bd90c8ac005c005cc89cc89e8c89cc89cc89cc89cc89d46a5d46a3d1a871a8b1a931957
theorem cn208 : gSafe mask 38 38 tn208 925311 2239488=true := by decide +kernel
noncomputable def tn209 : NCover := tree 0x632578c95e32578c95cc95e325b325732573257325754655cc95e8c94cc93cc93cc93cc93d8c91e32473247324b32478c8fcc8fe3243323f323f
theorem cn209 : gSafe mask 38 38 tn209 1671807 2239488=true := by decide +kernel
noncomputable def tn210 : NCover := tree 0x5598cadccadcc99e326732b332b332a78ca9e32af32ab32a732a3554a06ca07ca05c8f1c8f3cc9dd8ca5e329f32978ca6cca5cca4d1ec38c99cca3cca3d4c9dd226b226f532771aa732775195732774c9de8c97e3273325f326f326b63267326332631a9b325f
theorem cn210 : gSafe mask 38 38 tn210 427647 746496=true := by decide +kernel
noncomputable def tn212 : NCover := tree 0x6a32ff8cbfe32ff32ff32ff32ff32ff68cc0ccbfccc0ccbfccc0e33038cc0ccc0ccbfccbfccbfd632fb32f7832e30017001732f732f7548f1c32e30017001723cf0cb8c005c005d8cbce32f30cb8c005c005ccbcccbbe32eb32e78cb9ccb9c32e3001700175a32d732d732df32db32d78cb3e32d332cf32cf32cb632c732c38cb0ccb0ccafd32bb55281f281b281723c723cf
theorem cn212 : gSafe mask 38 38 tn212 676479 1492992=true := by decide +kernel
noncomputable def tn213 : NCover := tree 0x19432e3001700171957432e3001700178cc8e332333230cb8c005c005ccc7d6331b33138cc4ccc5ccc4ccaed51a9332bb1a9719578cc3e330f330f8cc3ccc3e330f330f330f533031957a33073303330333073303
theorem cn213 : gSafe mask 38 38 tn213 1422975 1492992=true := by decide +kernel
noncomputable def tn216 : NCover := tree 0x5551a8b1a871a8f86a4c6a4e1a931a938ae7c6a4c6a4cb52d19571957
theorem cn216 : gSafe mask 38 38 tn216 40575 331776=true := by decide +kernel
noncomputable def tn217 : NCover := tree 0x5a2d738b65cb64cb63cb5dcb46cb62e5a2b9f2d872b9f2d872d878b60e2b9f2d832d832d832a4b91a9ba2d772d772d7f2d7b2d77a2d738b59cb5bcb59e2d672d6b2d678b59e2d672d672d672d672d6746a6d46f0cb58cb57d62d5b8b46cb55cb46cb46e2d1b4b54c6f0e2d1b2d1b2d4f1a9b
theorem cn217 : gSafe mask 38 38 tn217 206463 331776=true := by decide +kernel
noncomputable def tn219 : NCover := tree 0x554b6ecb6dd4a05d281f281b4b6ccb6be8b5ccb5de2d972d8f2d932da72d1b5488ec88fd568cd4ac3d2b132b0f2b0b4b6ae8b5ce2d9367f72d972d772d1b2da762da78b5ce67f72d972d932d772d1b4b67d225b2aff
theorem cn219 : gSafe mask 38 38 tn219 123519 331776=true := by decide +kernel
noncomputable def tn221 : NCover := tree 0x15a2d772d738b63cb65cb64cb46cb69d226f4b75d2dd3226b51aa75227b077fc89dc77dd549f7c9f6d49fbc27eb27e727e349fcd27f727f324cb24d354b73d8b46cb69e2d738b64d9fdcb65cb5dc1dff22771df74b72d4b71d2e4b4b91d2e4356e0cb8ec1dff2dc31df7541dff22771df72dbf077fc89dc77dc1dff1d2b1df7
theorem cn221 : gSafe mask 38 38 tn221 289407 663552=true := by decide +kernel
noncomputable def tn222 : NCover := tree 0x647b0d4b7cc7afd2deb2def562dfb2deb2deb2df747afcb7cc7b0e47b0d4aaac7afd2def2deb54b7bcb7ad1ebf2de71ec3a47b0cb78cb77e2ddb2d6f2ddb62ddb2ddb2ddb1ec32ddb
theorem cn222 : gSafe mask 38 38 tn222 621183 663552=true := by decide +kernel
noncomputable def tn225 : NCover := tree 0x1552aab1ebf4aa9d42aa300172a9f91e3b1e3f478fc78ec2a9b00172a9752a932a8f2a8b1ec3552a875280b52813280f2a8727fb2a875524cb9527f349fdc9fcd27ef09fac9f9c9f8d27db27df2a832a7f24d341dff22771df7227b1aa752a7b0786c000c785d226b226f
theorem cn225 : gSafe mask 38 38 tn225 68223 331776=true := by decide +kernel
noncomputable def tn226 : NCover := tree 0x55554ac4cac3cac3cac2cac0d2b032247488fc88ed4897d2aff225b55229f48a8d22a748aac8abe548a5c8a6c8a4c8a3ca9fda19c8a2d228354ac0cabecabdd2b032aef5528334a0bca0ad54abad2aeb2ae72ae328272adf4a08d2adb52ad754ab4cab3cab2cab1d4ab0d2abf2abb2ab748f3d23c74a05d2ab32aaf
theorem cn226 : gSafe mask 38 38 tn226 234111 331776=true := by decide +kernel
noncomputable def tn227 : NCover := tree 0x555554ad4cad3c6f5c6f8d2b4b2b47552b432b3f2b3b52b372b332b2f4acacac9d522cf22cb22cb22d3546efc6eed4a16d41a3705ab27e32857068dc16ac9f8d2863285f1bc31a9b8a9fd51d035289f28a350a1eca26ca1cca25d4a1fc287b2877287350482ca23c73eca24d4120b288b1cfb288728835073fc13fc73eca1bca1bd473bd2b234ac7c73acac6cac5d195746a5d46a3d1a8b1a871a93
theorem cn227 : gSafe mask 38 38 tn227 151167 165888=true := by decide +kernel
noncomputable def tn228 : NCover := tree 0x1628a728a78a29ca29e28a728a78a29ca29e326f28a728a7628ab28ab91a4f08c0c005c691d2dff1a4f28ab928af4686d51a1f1a231a1f4689c687e551a1f4687c688d1a271a1f1a1b28af31ff51a1b54688c687c687d1a1f1a2728af4a2bd51a271a1f4687d1a1f1a231a1b
theorem cn228 : gSafe mask 38 38 tn228 26751 27648=true := by decide +kernel
noncomputable def tn233 : NCover := tree 0x1183f
theorem cn233 : gSafe mask 38 38 tn233 1695 41472=true := by decide +kernel
noncomputable def tn235 : NCover := tree 0x5518eb18ef18f318f7
theorem cn235 : gSafe mask 38 38 tn235 22431 82944=true := by decide +kernel
noncomputable def tn237 : NCover := tree 0x1554611c612c613c2907290328ff07e9c000c7e7c062f0017185b
theorem cn237 : gSafe mask 38 38 tn237 63903 165888=true := by decide +kernel
noncomputable def tn238 : NCover := tree 0x15518af4a5dc62cd55251f1cab5294b4a53d4a5bca5cd4a59ca5ad4a58d4a56ca55ca57ca54d54a4fd294329474a4ec2937293328ff292f0a41ca4aca49d201b1b731867518a7550707c005c706c708c1c2700171c1b1c17470ad4729c1ca31c9f1c9b55071ac719c718c71bc717d52043480ec1ca3203f1c9b1c77480dd20335202b2027202f070bc005c706d54188f0017188b4624c625d189f189b1887555290f42913001700170728ca45c726c1ca3291b1c9b0a47c005c005ca42ca48d186b186f18e3297b
theorem cn238 : gSafe mask 38 38 tn238 146847 165888=true := by decide +kernel
noncomputable def tn239 : NCover := tree 0x1460fd463dd18f3463ac63bd4a5ed5551c1741c2700171c1b41c1f00171c1b1c23541ca31c9f1c9b1ca741c2f00171c1b5480dd52027202b202f2033471dd204341ca3203f1c9b203b51c6f071ac719c718c717c70ac629d529234a42d41ca3291b1c9b4a43d0728ca45c726c2913001700170a47c005c005d186f186b4621d5189718930623c005c622d189b189f4619d42b8f00172b8b4947c72ad1b73201b462bd18b3297718e34062f0017185b50a41ca40ca3fd4612c611c613c1fa700031f9f
theorem cn239 : gSafe mask 38 38 tn239 8607 20736=true := by decide +kernel
noncomputable def tn241 : NCover := tree 0x1183f
theorem cn241 : gSafe mask 38 38 tn241 15519 41472=true := by decide +kernel
noncomputable def tn244 : NCover := tree 0x1518e35462cca5dc62bd54621d4626c627d0623c005c622d189718935186b186f4a48d4291f00170017541ca329171c9b0a44c005c005ca43c1ca3291b1c9b290b5470ad551c7750728c80fc726c80ec810d480cd202f4809c80ac80dd1c5f41c6b1c671c631c6f070bc005c706d0728c727c726c729d1c1751c230707c005c706c1c2700171c1b18a7546dcc806d472ac947d42907292b29274a4bd529472943293f42937293328ff293b4a52d54a5aca59d29535295f4a55ca56ca58d2973296f294f1867297b
theorem cn244 : gSafe mask 38 38 tn244 36255 165888=true := by decide +kernel
noncomputable def tn245 : NCover := tree 0x14062f0017185b41fa700031f9f5184f4611c612c2907290328ff
theorem cn245 : gSafe mask 38 38 tn245 119199 165888=true := by decide +kernel
noncomputable def tn246 : NCover := tree 0x5463cd18ef18eb18f7
theorem cn246 : gSafe mask 38 38 tn246 77727 82944=true := by decide +kernel
noncomputable def tn252 : NCover := tree 0x15a893ee24fb24fb8ae7cae7c93ec93ec93ec93ec93ec93ee093dc005c93ce093dc005c93ce093dc005c93cc24f7001724f3a2b9f093dc005c93ccae7c24f7001724f3093dc005c93cc24f7001724f3093dc005c93cd61d431d431d43874fc74fc74fd8866c866c866e1d3b1d3b1d3b
theorem cn252 : gSafe mask 38 38 tn252 5151 221184=true := by decide +kernel
noncomputable def tn255 : NCover := tree 0x5a2ba32ba38ae7cae7e2b9f2b9f2b9f2ba32ba381d2f1d2b18bfa2b9f8ae7cae7cae7cae7c1d2f1d2b18bf074bc74ac62fc1d2f1d2b18bf
theorem cn255 : gSafe mask 38 38 tn255 115743 1327104=true := by decide +kernel
noncomputable def tn257 : NCover := tree 0x651f4347d5d528d307d3c005c005c1f471d2b18bf1f531f5b47d6d1f4351f5341f471d2b18bf4a34c1f4f001700171f5795507d1c74ac62fd28d307d3c005c005c7d4c7d5c7d0c7d6c2ba704ff04fb8ae7e2b9f2b9f2b9f2b9f
theorem cn257 : gSafe mask 38 38 tn257 779295 2654208=true := by decide +kernel
noncomputable def tn258 : NCover := tree 0x54a35c258f00170017a0ae9c13fc13ed54aeed2bd354aefcaf0caf1d2bcb2bcf54aebcaecd4aebcaedcaebcaeacaf5caf6e2b9f2bdf2b9f52bd7552bb32baf52baf2bb72baf2bab4aeed2bd354af0caefcaf1d2bcf2bcb2bdb4af6d2bd754af4d4af3caf2d2bc74af0caefcaeed52baf4aedcaebd2bb32baf2bab
theorem cn258 : gSafe mask 38 38 tn258 2106399 2654208=true := by decide +kernel
noncomputable def tn259 : NCover := tree 0x141d2f1d2b18bf51f5b51f5747d4d07d1c74ac62fd07d3c005c005ca34c7d0d4258f0017001728d7258b
theorem cn259 : gSafe mask 38 38 tn259 336927 663552=true := by decide +kernel
noncomputable def tn260 : NCover := tree 0x42b9304ff04fb
theorem cn260 : gSafe mask 38 38 tn260 558111 663552=true := by decide +kernel
noncomputable def tn261 : NCover := tree 0x16024ac005c746c092b00171d1b024ac005c746d8a33ca33d07dac005c7d9ca33e1f731f731f73
theorem cn261 : gSafe mask 38 38 tn261 60447 110592=true := by decide +kernel
noncomputable def tn262 : NCover := tree 0x628c728c74191b0017191752b9b2b972b97
theorem cn262 : gSafe mask 38 38 tn262 32799 55296=true := by decide +kernel
noncomputable def tn263 : NCover := tree 0x654640d4752d1d471d4b19034643c642c63fd18ff54640d4752c751c752c640d190b190f54642c643d19034640c2b9304ff04fb18ff
theorem cn263 : gSafe mask 38 38 tn263 18975 27648=true := by decide +kernel
noncomputable def tn264 : NCover := tree 0x618fb18fb18fb
theorem cn264 : gSafe mask 38 38 tn264 12063 13824=true := by decide +kernel
noncomputable def tn265 : NCover := tree 0x6191f191f191f
theorem cn265 : gSafe mask 38 38 tn265 3423 3456=true := by decide +kernel
noncomputable def tn271 : NCover := tree 0x518f7463cd18eb18ef
theorem cn271 : gSafe mask 38 38 tn271 927 82944=true := by decide +kernel
noncomputable def tn275 : NCover := tree 0x118e3
theorem cn275 : gSafe mask 38 38 tn275 42399 663552=true := by decide +kernel
noncomputable def tn277 : NCover := tree 0x5204b518b3204718af
theorem cn277 : gSafe mask 38 38 tn277 374175 1990656=true := by decide +kernel
noncomputable def tn281 : NCover := tree 0x4204f00170017
theorem cn281 : gSafe mask 38 38 tn281 1037727 35831808=true := by decide +kernel
noncomputable def tn282 : NCover := tree 0x154629d50709c005c706d1c230707c005c706c705d555204341ca3203f1c9b203b1c775203352027202b202f203751c6f071ac719c718c717c1c2f00171c1b4729c1ca31c9f1c9b1c2b5461ac61bc808d18875189b189f5189318970623c005c622d5201b1b73201f1867
theorem cn282 : gSafe mask 38 38 tn282 12981663 35831808=true := by decide +kernel
noncomputable def tn285 : NCover := tree 0x12053
theorem cn285 : gSafe mask 38 38 tn285 24925599 322486272=true := by decide +kernel
noncomputable def tn286 : NCover := tree 0x1552023461ac61bd50623c005c622d189318974626c627c621d550728c727c726c729d541c6b1c671c631c6f1c5f520375202f480ac809c80cd50728c80fc726c80ec810c71dc1c2f00171c1b1c2b4705d0709c005c706d0707c005c706c708c629d18674807d1b73201b
theorem cn286 : gSafe mask 38 38 tn286 132421023 322486272=true := by decide +kernel
noncomputable def tn287 : NCover := tree 0x15186751b73201b201f518a7541c2700171c1b4708c1c1f00171c1b1c17541c2f00171c1b552043480ec1ca3203f1c9b1c775203352027202b202f203751c6f071ac719c718c717d0728c727c726c729c70ad5186f186b20234621d5189718930623c005c622d189f189b
theorem cn287 : gSafe mask 38 38 tn287 239916447 322486272=true := by decide +kernel
noncomputable def tn288 : NCover := tree 0x42057042f042b
theorem cn288 : gSafe mask 38 38 tn288 60757407 107495424=true := by decide +kernel
noncomputable def tn289 : NCover := tree 0x154807d201b1b731867518a7550707c005c706c708c1c2700171c1b1c17470ad4729c1ca31c9f1c9b551c775203b0728c80fc726c810d480cd4809c80ac80bc80dd1c5f41c6b1c671c631c6f070bc005c706d55189718930623c005c622d189b189f18874808d186b186f
theorem cn289 : gSafe mask 38 38 tn289 96589215 107495424=true := by decide +kernel
noncomputable def tn290 : NCover := tree 0x1462bd204718b3
theorem cn290 : gSafe mask 38 38 tn290 7009695 11943936=true := by decide +kernel
noncomputable def tn292 : NCover := tree 0x1518b3204718af
theorem cn292 : gSafe mask 38 38 tn292 3028383 11943936=true := by decide +kernel
noncomputable def tn294 : NCover := tree 0x1205b
theorem cn294 : gSafe mask 38 38 tn294 9000351 35831808=true := by decide +kernel
noncomputable def tn295 : NCover := tree 0x1555189b189f5189318970623c005c622c621d461bc61ac808d18a751c1751c230707c005c706c1c2700171c1b470ad4729c1ca31c9f1c9b41c2f00171c1b5541ca3203f1c9b203b20431c77552027202b202f2033203751c6f071ac719c718c717d18675201b1b73201f
theorem cn295 : gSafe mask 38 38 tn295 20944287 35831808=true := by decide +kernel
noncomputable def tn296 : NCover := tree 0x1881ac819e206354629d555480cd202f4809c80ac80dd1c7750728c80fc726c80ec810d1c5f41c6b1c671c631c6f070bc005c706d1ca70728c727c726c70ad1c1750707c005c706c708c1c2700171c1b52023461ac61bd54624c625c188f0017188b4627c626c621d5201b1b73201f1867205f
theorem cn296 : gSafe mask 38 38 tn296 32888223 35831808=true := by decide +kernel
noncomputable def tn298 : NCover := tree 0x5462bd204718b3206f
theorem cn298 : gSafe mask 38 38 tn298 5019039 17915904=true := by decide +kernel
noncomputable def tn300 : NCover := tree 0x69207b5204718b318af518af462cc811c81ec81ed5204718b318af081dc005c005d2073518b3204718af
theorem cn300 : gSafe mask 38 38 tn300 10991007 53747712=true := by decide +kernel
noncomputable def tn301 : NCover := tree 0x5518b3204718af5554624c625c188f0017188b4626c627c621d2023461ac61bd551c230707c005c706c1c2700171c1b1c17470ad41ca31c9f1c9b1ca741c2f00171c1b5471bc1c6b1c671c631c5f51c774810d203b0728c80fc726d5202f4809c80ac80cc80dc629d5201b1b73201f1867
theorem cn301 : gSafe mask 38 38 tn301 28906911 53747712=true := by decide +kernel
noncomputable def tn303 : NCover := tree 0x1462bd18b32047
theorem cn303 : gSafe mask 38 38 tn303 46822815 107495424=true := by decide +kernel
noncomputable def tn305 : NCover := tree 0x518674807d201b1b73
theorem cn305 : gSafe mask 38 38 tn305 100570527 214990848=true := by decide +kernel
noncomputable def tn308 : NCover := tree 0x420831d2b207f
theorem cn308 : gSafe mask 38 38 tn308 208065951 1934917632=true := by decide +kernel
noncomputable def tn310 : NCover := tree 0x195188750623c005c622d189318974627c626d461bc61ac808d5551c5f471bc1c6b1c671c6352037480cd480ac809c80bd1c775203b0728c80fc726c810c1c2f00171c1b41ca31c9f1c9b1ca71c2b54708c1c1f00171c1b0709c005c706c705c629d4629d4705d0709c005c706d1c230707c005c706d51ca70728c727c726d5471dd204341ca3203f1c9b203b552027202b202f203320374717d071ac719c718c71bc1c2f00171c1b1c2b55189f189b5189718930623c005c622c621d2023461bc61ac208f208b2087
theorem cn310 : gSafe mask 38 38 tn310 853038495 5804752896=true := by decide +kernel
noncomputable def tn311 : NCover := tree 0x12093
theorem cn311 : gSafe mask 38 38 tn311 2787956127 5804752896=true := by decide +kernel
noncomputable def tn312 : NCover := tree 0x154808d186b186f54188f0017188b4624c625d189b189f18875470ad41ca31c9f1c9b1ca7552037480cd202f4809c80ad4810d203b0728c80fc726c71dd1c5f471bc1c6b1c671c63070bc005c706d50707c005c706c708c1c2700171c1b1c1718a7
theorem cn312 : gSafe mask 38 38 tn312 4722873759 5804752896=true := by decide +kernel
noncomputable def tn313 : NCover := tree 0x1518a751c1741c2700171c1b4708c1c1f00171c1b541ca31c9f1c9b1ca741c2f00171c1b541c6b1c671c631c6f1c5f54810d203b0728c80fc726c71dd2037480cd202f480ac809c70ad55189718930623c005c622d189b189f18874808d186b186f
theorem cn313 : gSafe mask 38 38 tn313 1498011039 1934917632=true := by decide +kernel
noncomputable def tn314 : NCover := tree 0x12097
theorem cn314 : gSafe mask 38 38 tn314 423056799 644972544=true := by decide +kernel
noncomputable def tn316 : NCover := tree 0x194629d50709c005c706d1c230707c005c706c705d55480dd480bd202b202720335480ec1ca3203f1c9b20431c774717d1c6f071ac719c718c1c2f00171c1b4729c1ca31c9f1c9b1c2b5461ac61bc808d18875189f189b4188f0017188b4625c624c209b208b20875551ca70728c727c726d070bc005c706d51c774810d203b0728c80fc726d2037480cd202f4809c80ad41c6b1c671c631c6f1c5f1c2b4705d0709c005c706d0707c005c706c708c629d54626c627d4625c624c188f0017188b18875186f186b2023
theorem cn316 : gSafe mask 38 38 tn316 638047647 1934917632=true := by decide +kernel
noncomputable def tn317 : NCover := tree 0x1554627c626d4625c624c188f0017188b18874808d186f186b5541c1f00171c1b1c230709c005c706c705d1c2b50728c727c726c729d070bc005c706d550728c80fc726c80ec810c71dd203754809c80ac80bc80cd1c5f471bc1c6b1c671c6318a7
theorem cn317 : gSafe mask 38 38 tn317 1283020191 1934917632=true := by decide +kernel
noncomputable def tn318 : NCover := tree 0x4209f042f042b
theorem cn318 : gSafe mask 38 38 tn318 1927992735 1934917632=true := by decide +kernel
noncomputable def tn319 : NCover := tree 0x55204718b318af5186751b73201b201f518a755070bc005c706d51c7750728c80fc726c80ec810d20375480ac809c80bc80cd41c6b1c671c631c6f1c5f41ca31c9f1c9b1ca71c2b4705d41c1f00171c1b1c230709c005c706d4808d186f186b54626c627d4625c624c188f0017188b1887
theorem cn319 : gSafe mask 38 38 tn319 16962975 17915904=true := by decide +kernel
noncomputable def tn321 : NCover := tree 0x64829d4811c62cc62bd462bd18b3204755541c2f00171c1b5471bc1c6b1c671c631c5f5480cd202f480ac809c80dd1c775203b0728c80fc726c810d0728c727c726c729c70ad1c1750707c005c706c708c1c2700171c1b18a755189b189f5189718930623c005c622c621d461bc61ac808d4807d201b1b73186720a3
theorem cn321 : gSafe mask 38 38 tn321 1701279 5971968=true := by decide +kernel
noncomputable def tn322 : NCover := tree 0x5462bd18b32047882bc20ab0017001754807d1b73201b186754621d4626c627d4624c625c188f0017188b4808d186f186b4629d555071ac719c718c71bc717d480dd2033480bd2027202b52043480ec1ca3203f1c9b1c77070bc005c706d1ca70728c727c726c70ad1c1751c230707c005c706c1c2700171c1b
theorem cn322 : gSafe mask 38 38 tn322 3691935 5971968=true := by decide +kernel
noncomputable def tn323 : NCover := tree 0x560335204718b318af
theorem cn323 : gSafe mask 38 38 tn323 5682591 5971968=true := by decide +kernel
noncomputable def tn325 : NCover := tree 0x68835e20df8837c837c836c835d8833c834c833d20cb200b5200b20cb520c320c750801c005c005c20030017001747f5d882cd51ffb47fdc1ff304ff1fef1ffb47f6d1fdf41feb000318bf07f9c10bc7f8d51fdf41fe7042f1fe307fac000c62fc7f6d507fcc13fc7fbc7fdc7fec7fec1fff001700178828d4802c832d55541ff304ff1fef1ff71ffb1ffb47f6d41fe7042f1fe307fac000c62fc7f7c1fff001700171fd742003001700170801c005c005d20c720c3620a720a78829c829c829d200b4201700172013200f
theorem cn325 : gSafe mask 38 38 tn325 208287 995328=true := by decide +kernel
noncomputable def tn326 : NCover := tree 0x65200b883dc838c838d8838c83cc838c838c838ea881ec83bc83bc83bc83bc838c838d4838e20e320e320eb620e720e320e3200b206f
theorem cn326 : gSafe mask 38 38 tn326 540063 995328=true := by decide +kernel
noncomputable def tn327 : NCover := tree 0x5a204b204b204b8812c812c812c812e204b8812c812c812e204b204b204b
theorem cn327 : gSafe mask 38 38 tn327 871839 995328=true := by decide +kernel
noncomputable def tn329 : NCover := tree 0x519271923
theorem cn329 : gSafe mask 38 38 tn329 125343 331776=true := by decide +kernel
noncomputable def tn332 : NCover := tree 0x695206f1f8b47ddd1f7b210b4613c840d4840c613d47e2c1fb700171fb3521231f7b1f7798847c846e211b211f211b4613c840d4840c613d8845c845c844d07edc005c7ecc7e2e210f8843c843c81ec843d4613c840d47e2c1fb700171fb347ddd1f7b210ba20fb8841c83ec83ec83ed4613c840e20ff20fb20ff20fb
theorem cn332 : gSafe mask 38 38 tn332 291231 1990656=true := by decide +kernel
noncomputable def tn333 : NCover := tree 0x6485ee885dd47dde217321732173213fa085bc10bc85ae2163216721630857c856c855c21530017001708afc005c005e2147a21478851c852c851c851c851c851c850d213f6213b884dc84dc84ec84dc7ddd547dee2133212f884cc84cc84bc7ddd1f8b07edc005c7ecd184f4611c612e20a368829c829c829c829c829d4612c611c613d212b8849e2127212721272127
theorem cn333 : gSafe mask 38 38 tn333 954783 1990656=true := by decide +kernel
noncomputable def tn334 : NCover := tree 0x18812e204ba204ba204b218f204b204b204b204b204b204b204b547e2d4862c861c860d1f77a204b204b217f204b204b51847184b184f
theorem cn334 : gSafe mask 38 38 tn334 1618335 1990656=true := by decide +kernel
noncomputable def tn335 : NCover := tree 0x518531857
theorem cn335 : gSafe mask 38 38 tn335 623007 663552=true := by decide +kernel
noncomputable def tn336 : NCover := tree 0x1183f
theorem cn336 : gSafe mask 38 38 tn336 21663 41472=true := by decide +kernel
noncomputable def tn342 : NCover := tree 0x1a8867c867e219f219f8867c868c867c867d4204f001700170813c005c005d0813c005c005c092b00171d1b5024ac005c746c864d219754866c74ed1d3f1d431f6355474fc750d1d3b219b1f6321974092b00171d1b2193
theorem cn342 : gSafe mask 38 38 tn342 11295 1492992=true := by decide +kernel
noncomputable def tn343 : NCover := tree 0x158092b00171d1b024ac005c746e024ac005c746c092b00171d1b024ac005c746e8864c864c864c864c21af21ab21a76086bc86ac869e5474ec866d1d3f1d431f6347d8d4866c74ed1d431d3f54750c74fd1d3b219b1f6347d8d4866c74ed1d3f1d438865c816e219721972197
theorem cn343 : gSafe mask 38 38 tn343 508959 1492992=true := by decide +kernel
noncomputable def tn344 : NCover := tree 0x555219b1d3b4750c74fc7d8c865d51f6f07dac005c7d9c7dcc092b00171d1b
theorem cn344 : gSafe mask 38 38 tn344 1006623 1492992=true := by decide +kernel
noncomputable def tn346 : NCover := tree 0x621b35219747d8d474ec866d1d431d3f4864c092b00171d1b20b3
theorem cn346 : gSafe mask 38 38 tn346 177183 1492992=true := by decide +kernel
noncomputable def tn348 : NCover := tree 0x1951f6351d3f1d434866c74ec865d2193024ac005c746d4092b00171d1b219355219b1d3b4750c74fc7d8c865ea5219754866c74ed1d3f1d431f634864c092b00171d1b21b7547d8d4750c74fd219b1d3b21974092b00171d1b219352193024ac005c746d219754750c74fd1d3b219b1f6355474ec866d1d3f1d431f6321974864c092b00171d1b5024ac005c746c864d219747d8d4866c74ed1d3f1d43547d8d474fc750d1d3b219b21974092b00171d1b2193
theorem cn348 : gSafe mask 38 38 tn348 674847 4478976=true := by decide +kernel
noncomputable def tn349 : NCover := tree 0x120a7
theorem cn349 : gSafe mask 38 38 tn349 2167839 4478976=true := by decide +kernel
noncomputable def tn350 : NCover := tree 0x120a3
theorem cn350 : gSafe mask 38 38 tn350 3660831 4478976=true := by decide +kernel
noncomputable def tn351 : NCover := tree 0x1820ab0017001721bb21bb
theorem cn351 : gSafe mask 38 38 tn351 1172511 1492992=true := by decide +kernel
noncomputable def tn352 : NCover := tree 0x1aa0143014321c3014301430143014301438050c050e21bf01430143
theorem cn352 : gSafe mask 38 38 tn352 343071 497664=true := by decide +kernel
noncomputable def tn353 : NCover := tree 0x61d171d174191b001719171937
theorem cn353 : gSafe mask 38 38 tn353 94239 165888=true := by decide +kernel
noncomputable def tn354 : NCover := tree 0x518ff5190b190f4640d190351d471d4b1d4b
theorem cn354 : gSafe mask 38 38 tn354 52767 82944=true := by decide +kernel
noncomputable def tn355 : NCover := tree 0x118fb
theorem cn355 : gSafe mask 38 38 tn355 32031 41472=true := by decide +kernel
noncomputable def tn356 : NCover := tree 0x1191f
theorem cn356 : gSafe mask 38 38 tn356 6111 10368=true := by decide +kernel
noncomputable def tn364 : NCover := tree 0x1519934661d198f198b1997
theorem cn364 : gSafe mask 38 38 tn364 3519 995328=true := by decide +kernel
noncomputable def tn366 : NCover := tree 0x1465fd19a7521d7400ef001721d321cf21cb
theorem cn366 : gSafe mask 38 38 tn366 252351 497664=true := by decide +kernel
noncomputable def tn367 : NCover := tree 0x1204b
theorem cn367 : gSafe mask 38 38 tn367 86463 248832=true := by decide +kernel
noncomputable def tn368 : NCover := tree 0x69519a74872d400ef001721d321cf21d7197f54664d4662c663c661c665e16fdc10bd8bcc85cd8bbc876c82cd654661d198b198f199319974665d5198f198b1987199320a78829c1fc7000363c362f754872d21d74873c00ef001721d319a7197f62eb
theorem cn368 : gSafe mask 38 38 tn368 169407 248832=true := by decide +kernel
noncomputable def tn369 : NCover := tree 0x11983
theorem cn369 : gSafe mask 38 38 tn369 44991 82944=true := by decide +kernel
noncomputable def tn370 : NCover := tree 0x1a421df0017196f547cdd1f3b1f371f3f51f331f2f51f171f13947c7d1f2b07c9c005c7c8c7c6c20ab0017001720af551f2f1f335507c9c005c7c8c7cac7c7c7c6d1f131f1747cfd1f3747cdc7cec21df0017196f421df0017196f551f131f1747c6d47cac1f2700171f231f1f47cbc7ccd51f371f3b1f371f3f5547cdc7cec7cdc7cfd547c7d1f2b07c9c005c7c8c7c6d1f171f1347cbc7ccc21df0017196f204b
theorem cn370 : gSafe mask 38 38 tn370 24255 41472=true := by decide +kernel
noncomputable def tn371 : NCover := tree 0x11967
theorem cn371 : gSafe mask 38 38 tn371 13887 20736=true := by decide +kernel
noncomputable def tn374 : NCover := tree 0x68050c050e0143a014301438050c050e014301438050e014321e70143014301430143014301438050e8050c050c21e300170017014301430143
theorem cn374 : gSafe mask 38 38 tn374 8703 62208=true := by decide +kernel
noncomputable def tn378 : NCover := tree 0x519af882bd5519cb519b319b70772c005c005c672d19cf41dcb001700171dcf541dcb0017001719df0772c005c005c678d19e7551a0b4682c683c681d19f7067fc005c67ed19eb067cc005c67bc20ab00170017
theorem cn378 : gSafe mask 38 38 tn378 29439 746496=true := by decide +kernel
noncomputable def tn379 : NCover := tree 0x655551a0f1a0b1a0b1a07467dc19ff001719fb467ac19f3001719ef19e754673d0772c005c005c773d19cb50772c005c005d19b319b719cb4678d0772c005c005d19df0772c005c005c66bd19af519e75419ff001719fb19f751a0b4683c682c681d067cc005c67bc67ad50772c005c005d0772c005c005c677c678d51dcf0772c005c005c673d4672d466dc66cc1dcb0017001719cb20a7
theorem cn379 : gSafe mask 38 38 tn379 278271 746496=true := by decide +kernel
noncomputable def tn380 : NCover := tree 0x519af554773c1dcb0017001719cf4672d19cb519b719b30772c005c005d519df0772c005c005c1dcb0017001719e35467ac19f3001719ef51a0751a0b1a0f1a0b467dc19ff001719fb19e7
theorem cn380 : gSafe mask 38 38 tn380 527103 746496=true := by decide +kernel
noncomputable def tn381 : NCover := tree 0x6194b194b194b
theorem cn381 : gSafe mask 38 38 tn381 153855 248832=true := by decide +kernel
noncomputable def tn382 : NCover := tree 0x5558741c741c741e193f193f193f864fc64fc64fe193f193f193f864fc64fc64fe193f193f193f
theorem cn382 : gSafe mask 38 38 tn382 91647 124416=true := by decide +kernel
noncomputable def tn385 : NCover := tree 0x6206f881be206f206f206f206fa821eb00170017206f206f206f206f206f206f
theorem cn385 : gSafe mask 38 38 tn385 50175 559872=true := by decide +kernel
noncomputable def tn386 : NCover := tree 0x15193f464fd464fd193f1d07193f519af554681d4682c683c682d067fc005c67ec67dd19eb067cc005c67bc679d519cf4773c1dcb001700174672d19cb41dcb00170017466dc66cd19e341dcb0017001741dcb0017001719df194b
theorem cn386 : gSafe mask 38 38 tn386 236799 559872=true := by decide +kernel
noncomputable def tn387 : NCover := tree 0x6a081dc005c005e2217a221722178221b00170017221722172217221722178885c885c2077001700172213881cc883e2073881ce2073220b2073207320738880e8880c880c880c880c880e220322038881c880c880e5194b087cc005c005d193f464fd5193f1d07193f193fa21ff8824c824c824c87fe21ff21ff887fc87fc87ec87dc21f300170017
theorem cn387 : gSafe mask 38 38 tn387 423423 559872=true := by decide +kernel
noncomputable def tn388 : NCover := tree 0x5464fd193f464fd4741c64fc64fd194b6881ae5519eb067cc005c67bd419ff001719fb19f754683c682c682c681c679d54672d466cc66dc1dcb0017001719cb4673d0772c005c005c773d519df0772c005c005c1dcb0017001719e32063205f2067205b5541dcb001700171dcf19cf5519b719b30772c005c005c672c672d19e3519df0772c005c005c1dcb001700174679d419f3001719ef19eb51a0751a0f1a0b1a0b419ff001719fb19f719af
theorem cn388 : gSafe mask 38 38 tn388 112383 186624=true := by decide +kernel
noncomputable def tn390 : NCover := tree 0x55193f464fd193f1d07193f193f
theorem cn390 : gSafe mask 38 38 tn390 174591 373248=true := by decide +kernel
noncomputable def tn394 : NCover := tree 0x60815c10bc10ad519e3519df0772c005c005c1dcb00170017541dcb001700171dcf19cf4672d41dcb00170017466cc66dc672d19e75067cc005c67bc67ad419ff001719fb19f74681d4683c682c682e5519eb067cc005c67bd467dc19ff001719fb4681d1a0b4682c683c679d55466cc66dc1dcb0017001719cb19cb4673d1dcf0772c005c005d50772c005c005c677c1dcb0017001719e3550772c005c005d19df0772c005c005c678d51dcf0772c005c005c673d4672d466dc66cc1dcb0017001719cb551a0751a0b1a0f1a0b419ff001719fb19f7467ac19f3001719ef19e72053
theorem cn394 : gSafe mask 38 38 tn394 361215 4478976=true := by decide +kernel
noncomputable def tn395 : NCover := tree 0x1221f
theorem cn395 : gSafe mask 38 38 tn395 1854207 4478976=true := by decide +kernel
noncomputable def tn396 : NCover := tree 0x4204f00170017
theorem cn396 : gSafe mask 38 38 tn396 3347199 4478976=true := by decide +kernel
noncomputable def tn397 : NCover := tree 0x119af
theorem cn397 : gSafe mask 38 38 tn397 1107711 1492992=true := by decide +kernel
noncomputable def tn398 : NCover := tree 0x1194b
theorem cn398 : gSafe mask 38 38 tn398 734463 746496=true := by decide +kernel
noncomputable def tn403 : NCover := tree 0x66088ac10bc10ac887c204f001700178204f00170017088ac10bc10ac887ea20732213081dc005c005c21f3001700172203206f22272223
theorem cn403 : gSafe mask 38 38 tn403 19071 497664=true := by decide +kernel
noncomputable def tn405 : NCover := tree 0x6223320a7222f
theorem cn405 : gSafe mask 38 38 tn405 184959 1492992=true := by decide +kernel
noncomputable def tn406 : NCover := tree 0x56082ac005c005c82bd5225f225b0895c894c893d5224b22472243488fc88ec1df31def1deb2237
theorem cn406 : gSafe mask 38 38 tn406 682623 1492992=true := by decide +kernel
noncomputable def tn409 : NCover := tree 0x4226712ef2263
theorem cn409 : gSafe mask 38 38 tn409 1180287 13436928=true := by decide +kernel
noncomputable def tn410 : NCover := tree 0x12173
theorem cn410 : gSafe mask 38 38 tn410 5659263 13436928=true := by decide +kernel
noncomputable def tn413 : NCover := tree 0x4216f042f216b
theorem cn413 : gSafe mask 38 38 tn413 10138239 120932352=true := by decide +kernel
noncomputable def tn416 : NCover := tree 0x547b0d41e271e231e1f5478ec78fd0482c0f6c78dd1e2f1e331e2b5551e571e531e4f541e631e5f1a5f1e671e6b1e5b4792d1e474790c791d551eb747aec7adc7acd47a8d1eab07a9c005c005c7abd547a0d47a5d1e9347a3d1e8b1e871e9b479fd1e771e7b1e731e9f1e6f1ebf5227f5489ec1dff22771df722731aa75226f226b41e1b00031e1750786c13fc785d1e134783d1e0b1e071e03
theorem cn416 : gSafe mask 38 38 tn416 50449023 725594112=true := by decide +kernel
noncomputable def tn417 : NCover := tree 0x141df31def1deb5488fc88ed22434892c891d4896c897d55522af22ab22a722a3229f548a6c8a5c8a4c8a3c8a2d22872283
theorem cn417 : gSafe mask 38 38 tn417 413246079 725594112=true := by decide +kernel
noncomputable def tn419 : NCover := tree 0x155225f225b52287228348a2d48a7d48a9d22af22ab22a348a3d48a5c8a6c8a4d5224b22472243488fc88ec1df31def1deb
theorem cn419 : gSafe mask 38 38 tn419 171381375 725594112=true := by decide +kernel
noncomputable def tn420 : NCover := tree 0x55550482c0f6c78dd1e331e2f478fc78ec78ac1e271e231e1f47afd479bd47a7d1e73547a6d51e8f47a1c7a2c7a4c7a5c7a0d479ec79dc79fd47acd1eb747adc7aed1eaf47a8d07a9c005c005c7aad51e5b479ad0798c797c697c799d4794c795c793d51e431e471e471e4b1ec35489ac89bd54784d4782c781c783c1e1b04ff1e171e030786c000c785d46a9d2273489ec1dff22771df7227f
theorem cn420 : gSafe mask 38 38 tn420 534178431 725594112=true := by decide +kernel
noncomputable def tn421 : NCover := tree 0x12167
theorem cn421 : gSafe mask 38 38 tn421 292313727 362797056=true := by decide +kernel
noncomputable def tn425 : NCover := tree 0x141df31def1deb5488ec88fd22434892c891d5228722835548a9d22af22ab22a3229f48a3d48a6c8a5c8a4c8a2d225f225b
theorem cn425 : gSafe mask 38 38 tn425 90759807 2176782336=true := by decide +kernel
noncomputable def tn426 : NCover := tree 0x547b0d55478cc78bc120b03db1e37478fc78ec78ac1e271e231e1f5479bd51e73547a6d47a4d1e8f47a2c7a1c7a5c7a0d1e7f479ec79dc7a7d547aec7adc7adc7acd1eaf507a9c005c005c7aac7a8d4792d4791c790c791d4793d1e531e5754799c1e631e5f1a5f1e6b1e5b1ebf541e1b00031e174780d4784d4781c782c783c1e1b04ff1e17489bc89ad46a9d489ec1dff22771df72273227f
theorem cn426 : gSafe mask 38 38 tn426 1179150975 2176782336=true := by decide +kernel
noncomputable def tn427 : NCover := tree 0x422b300170017
theorem cn427 : gSafe mask 38 38 tn427 453556863 1088391168=true := by decide +kernel
noncomputable def tn428 : NCover := tree 0x122b7
theorem cn428 : gSafe mask 38 38 tn428 816353919 1088391168=true := by decide +kernel
noncomputable def tn429 : NCover := tree 0x122bb
theorem cn429 : gSafe mask 38 38 tn429 211692159 362797056=true := by decide +kernel
noncomputable def tn431 : NCover := tree 0x155223b223f52247224b22435225f225b522832287548a7d22a348a9d22af22ab48a3d229348a5c8a6c8a2c1df31def1deb
theorem cn431 : gSafe mask 38 38 tn431 332624511 725594112=true := by decide +kernel
noncomputable def tn432 : NCover := tree 0x547b0d51e2b51e3f1e3b51e2f1e330482c0f6c78dc1e271e231e1f47afd554799c1e631e5f1a5f1e6b1e5b4793d1e531e5751e474790c791c792d5551e7b1e771e7f47a0d51e9347a3d1e871e8b1e971e9b1e731e9f5507a9c005c005c7aac7a8c7abd1eb347add1ebb1eb71e6f5227f46a9d489ec1dff22771df722735226b226f51e0341e1b04ff1e1751e0f4782c781c784c1e1b00031e17
theorem cn432 : gSafe mask 38 38 tn432 695421567 725594112=true := by decide +kernel
noncomputable def tn433 : NCover := tree 0x4215300170017
theorem cn433 : gSafe mask 38 38 tn433 23575167 40310784=true := by decide +kernel
noncomputable def tn434 : NCover := tree 0x422bf00170017
theorem cn434 : gSafe mask 38 38 tn434 37012095 40310784=true := by decide +kernel
noncomputable def tn435 : NCover := tree 0x122c3
theorem cn435 : gSafe mask 38 38 tn435 2673279 4478976=true := by decide +kernel
noncomputable def tn436 : NCover := tree 0x120b3
theorem cn436 : gSafe mask 38 38 tn436 4166271 4478976=true := by decide +kernel
noncomputable def tn437 : NCover := tree 0x1204b
theorem cn437 : gSafe mask 38 38 tn437 350847 497664=true := by decide +kernel
noncomputable def tn439 : NCover := tree 0x14655ea20a751a9351a8b1a871a8f1a9746a5d1a9346a3d1a8b1a87546a3d1a871a8b1a931a9746a5d51a8b1a871a8f1a9351a9351a871a8b1a8f1a97204b
theorem cn439 : gSafe mask 38 38 tn439 102015 331776=true := by decide +kernel
noncomputable def tn440 : NCover := tree 0x169422f7000322f322ef1a9b888bc88cc829d48bac22e7001722e31a9b46a6d522df46efc6eec6f0d88b6e206f8880c21f3001700178884c81cc20770017001708b5c005c005e088ac10bc10ac887c204f0017001748b4d22cb48b3c8b2c812d51cf31cf722c7541cff04ff1cfb0739c005c005c1ce7001700174740c1ce700170017
theorem cn440 : gSafe mask 38 38 tn440 267903 331776=true := by decide +kernel
noncomputable def tn443 : NCover := tree 0x65554687c688c687d1a1f1a271a1b468ad468bd068dc16ac68cc1a3f00031a3b1a2f4693c230300171a4750696c7b5c694d0699c698c697d469dd22fb41a7f1a631a5f1a7b41a731a631a5f22ff1a8320b354230300171a471a4f51a1b51a1f4687c688d1a271a1f51a2f5068fc000c68ec1a3705ab1a331a2f1a2b46a0d0696c7b5c694d5069cc698c697c8bfd5069fc698c697c69ec8bec69dc1a671a631a5f
theorem cn443 : gSafe mask 38 38 tn443 60543 746496=true := by decide +kernel
noncomputable def tn444 : NCover := tree 0x1946a0d0696c7b5c694d51a7751a7b069fc698c697c8bed069cc698c697c8bfc1a671a631a5f54686d4687c689d1a1f4687c688d51a2f41a3f00031a3b068dc16ac68cc68bc68ad1a4f08c0c005c691c82bc20ab00170017
theorem cn444 : gSafe mask 38 38 tn444 309375 746496=true := by decide +kernel
noncomputable def tn445 : NCover := tree 0x654230300171a471a4f551a1f1a274687d1a231a1f1a1b468ad1a2f5068dc16ac68cc1a3f00031a3b1a2f46a0d0696c7b5c694d0699c698c697d41a731a631a5f22ff522fb469ec1a7f1a631a5f1a77541a5b1ed71a53548bfc1a731a631a5f469dd41a7f1a631a5f1a7b22fb0699c698c697c6a0d4693c230300171a475468bd1a2f41a3f00031a3b068dc16ac68cc68ad54688c687c687d1a1f1a271a1b20a7
theorem cn445 : gSafe mask 38 38 tn445 558207 746496=true := by decide +kernel
noncomputable def tn446 : NCover := tree 0x151a835551a7b069fc698c697c8bec69dd22ff069cc698c697c1a671a631a5f0696c7b5c694d51a2b468bd1a2f41a3705ab1a33068fc000c68ed1a1b51a1f4687c688d1a271a1f4230300171a471a4f
theorem cn446 : gSafe mask 38 38 tn446 143487 248832=true := by decide +kernel
noncomputable def tn447 : NCover := tree 0x1204b
theorem cn447 : gSafe mask 38 38 tn447 226431 248832=true := by decide +kernel
noncomputable def tn448 : NCover := tree 0x11963
theorem cn448 : gSafe mask 38 38 tn448 39807 41472=true := by decide +kernel
noncomputable def tn451 : NCover := tree 0x55515f3457cc57dc57ed16b745aed45bbc5afc5b0d16071603135b
theorem cn451 : gSafe mask 38 38 tn451 2223 10368=true := by decide +kernel
noncomputable def tn456 : NCover := tree 0x1205b
theorem cn456 : gSafe mask 38 38 tn456 7407 559872=true := by decide +kernel
noncomputable def tn457 : NCover := tree 0x1a232751d670050c005c500d5230f48c3c552c8c4d5050cc000c50bd14374231b0017231714431daf1dab08c8c86ac869c8c7e5476ad1daf514374510c231b00172317050cc000c50bd5230f154b230f23134759c01430017140350050c005c500c759d554510c231b001723171437050cc000c50bc76bc76ad23135154b230f230f548c4d230f48c3c552d1dab5050cc000d7e7d4231b00175fa3144314371daf4014300175f6f1d67
theorem cn457 : gSafe mask 38 38 tn457 194031 559872=true := by decide +kernel
noncomputable def tn458 : NCover := tree 0x540143001714031d675476bd050cc000c50bd14374510c231b001723171dab48c4d4569d5159b159f15a323634552d5157b4559d455ad1573156f15778819c81ae205f54553d556acd17a8c005ce17d5ab75f8b5f7357e3d7e1d235748d4d08d3c10bc8d2d48d1c8d0c8cfc555d15634232f0003232b48ced48cdc8ccc232f04ff232b2063455fc014300171583
theorem cn458 : gSafe mask 38 38 tn458 380655 559872=true := by decide +kernel
noncomputable def tn459 : NCover := tree 0x1560813c005c005d55157b51577455ad156f1573156794558d48ced48ccc8cdc232f04ff232b08cbc000c8cad548d5d23534234f042f234b48cfd23472343556acd19ffc64dd7e0d5f8b5ab75f7357e1d7e3c553c555c8dbc8dad157f0050c005c560c552d15a748d8d15a34567c566c8d9c8c4d1dab5050cc000c50bd4231b00172317144314371daf4759c014300171403
theorem cn459 : gSafe mask 38 38 tn459 69615 186624=true := by decide +kernel
noncomputable def tn460 : NCover := tree 0x1881be88dec81cc20770017001751d670050c005c500c8ddd23734759c01430017140350050c005c500c759d476ad414330003142f508c6c005c8c5c510c50dc76bd515a748d8d4566c567c568d154b50050c005c560c55fd455ed5156b455bc55cc55dc559d4558d48ced08cbc13fc8cad2337233308cbc000c8cad15574553d55f8f5f8757dcd5ab355ab75f8b59d3523534234f042f234b48cfd2343234723572313
theorem cn460 : gSafe mask 38 38 tn460 131823 186624=true := by decide +kernel
noncomputable def tn461 : NCover := tree 0x1204b
theorem cn461 : gSafe mask 38 38 tn461 28143 62208=true := by decide +kernel
noncomputable def tn462 : NCover := tree 0x1a2393238f20a7238b882ce217323872383237f
theorem cn462 : gSafe mask 38 38 tn462 48879 62208=true := by decide +kernel
noncomputable def tn464 : NCover := tree 0x1138f
theorem cn464 : gSafe mask 38 38 tn464 17775 41472=true := by decide +kernel
noncomputable def tn466 : NCover := tree 0x11383
theorem cn466 : gSafe mask 38 38 tn466 38511 82944=true := by decide +kernel
noncomputable def tn469 : NCover := tree 0x1a20b3237f97d9c85cc8e0d7ace239320a7238f
theorem cn469 : gSafe mask 38 38 tn469 79983 497664=true := by decide +kernel
noncomputable def tn470 : NCover := tree 0x1204b
theorem cn470 : gSafe mask 38 38 tn470 245871 497664=true := by decide +kernel
noncomputable def tn472 : NCover := tree 0x154518d4516c515c517c506d1d5b162b
theorem cn472 : gSafe mask 38 38 tn472 162927 165888=true := by decide +kernel
noncomputable def tn473 : NCover := tree 0x1134f
theorem cn473 : gSafe mask 38 38 tn473 4815 5184=true := by decide +kernel
noncomputable def tn476 : NCover := tree 0x5554033e4032c031c030c030c02fd00bb402dea00af00af802cc02bc02bc02bc02bc00ab001700a7002ac005c029d00a3009f009b006f
theorem cn476 : gSafe mask 38 38 tn476 315 46656=true := by decide +kernel
noncomputable def tn478 : NCover := tree 0x5006b55004ac005c049c048d50047c005c046c045d50113010f010b4041d003bc005c03ac010300ff00fb403dd003bc005c03ad00f3003bc005c03ac018d500e74038d00df00db0057a00d300d3a00d300d700d300d300d300d3a00d300d3a00d300d300d300d300d300d300d3
theorem cn478 : gSafe mask 38 38 tn478 23643 93312=true := by decide +kernel
noncomputable def tn480 : NCover := tree 0x1400fd400ad8052c052d003301470037400ed401430017013f013b4013700170133012f
theorem cn480 : gSafe mask 38 38 tn480 70299 186624=true := by decide +kernel
noncomputable def tn481 : NCover := tree 0x15001f5401cb01c701c35601bf01bb01b7406cc06bd806ac069c068d0066c067c064c019b019701930063c062c061d68060e0183a0183018301530183018301830183018301835405fd017b0177405cc05bda016b016b805ac05ac05ac05ac05ac059c01630017015f015b68055e01574055c008c055c055c055c055d4055c024e8053e014f8053c053e014f0153014f014f014f014f014f
theorem cn481 : gSafe mask 38 38 tn481 163611 186624=true := by decide +kernel
noncomputable def tn484 : NCover := tree 0x154026d54033c030c02fd00bb402dc00ab001700a74028c020b00170207006f55515b4d5b5c03ed54010300ff00fb003bc005c03ac041d4044c043c042d0047c005c046c045d004ac005c049c048c018d4015d500df00db00e300e754010c011c012d4014d01ef5501fb01f701f3007fc005c005c080c013c01ad4055d001f5501834059d017f01e70058c005c057d5407ad01af01b34068d0066c065c064c019b019f01930063c062c061c01cb01c701c3015b5400ed404ec01430017013f404bc0137001701335014b0037002b003f
theorem cn484 : gSafe mask 38 38 tn484 8091 209952=true := by decide +kernel
noncomputable def tn486 : NCover := tree 0x1555400dc052c00ad003b5004dc005c04cc04bd0050c005c04fc04ec00fd01575015b50072c071c070d0063c062c061d4068d0066c065c064c019b019f0193407ad01b301af401630017015f4060d405fc079c059c007d006b5500e7500df00db00e3005754011c010c012d004f501ef5407cd01f701fb007fc005c005c080c014d515b4d5b5c03ed50107400ef001700eb0040c03fc03ed4044c043c042d01170047c005c046d0123004ac005c049c018d006f4026d4028c020b0017020754033c030c02fd402dc00ab001700a700bb
theorem cn486 : gSafe mask 38 38 tn486 78075 629856=true := by decide +kernel
noncomputable def tn487 : NCover := tree 0x15006f54020b0017020700a35400ab001700a700b700bb402fd00cf00c3009b555004b4010c011d55007fc005c005d407ec07dc07cc080c07bc014c013d00574039d00e34037c036d00635004ac005c049c048d15b4d5b5c03ed4011f0017011b011754010300ff00fb003bc005c03ac041d010b4044c043c01ad400fd400ad0037014b5401430017013f013b404bc013700170133003b5001f5401630017015f54079c05fc059c060d550066c065c064c019b019f019301a3501b301af01eb0063c062c061c01cb01c701c3015b0157
theorem cn487 : gSafe mask 38 38 tn487 288027 629856=true := by decide +kernel
noncomputable def tn488 : NCover := tree 0x15401ad54048c012b0017012754045c011f0017011b5010b4043c044d01074010300ff00fb003bc005c03ac56d356d700fb006354013d005350203401ff00170017407cd01fb01f701ef4012d0047004354038d00db00df00e700575554018f018b0187501eb406bc06cd4019b019f01930066c065c064c068c01cb01c701c3501834059d01e7017f0058c005c057c056c007c055d55012f004dc005c04cd013b0050c005c04fc00ed4052c00dc00ac00fd4026d500bf4030c033d00bb400ab001700a700b74020b0017020700a3006f
theorem cn488 : gSafe mask 38 38 tn488 497979 629856=true := by decide +kernel
noncomputable def tn489 : NCover := tree 0x15006f54028c020b001702075402dc00ab001700a700bb500c300cf00bf009b55001f4056d401cb01c701c34018f018b01875406cc06bc07ad4019b019f01930066c065c064c068d5405fc079c059c060c01630017015f0157400fd400ad0037014b400ed4013700170133012f404ec01430017013f401ad4018d54011f0017011b01175010b4043c044d400ef001700eb0040c03fc03ec041c56d356d700fb4048c012b0017012755407bd0203401ff00170017501f701fb01f30053004f4012d004300474015d00e7500db00df00e3
theorem cn489 : gSafe mask 38 38 tn489 148059 209952=true := by decide +kernel
noncomputable def tn490 : NCover := tree 0x1554018d4012b001701270123456d356d700fb54042d010f01134041d0040c03fc03ec00ef001700eb4011f0017011b01175005754036c037c038c039d4013d0053407bd0203401ff00170017407cd01fb01f74012d00470043006b55003b5013b0050c005c04fd004dc005c04cc04bd002b400dc052c00fd01574007d015b50072c071c070d0063c062c061d4068d0066c067c064c019b01970193407ad01af01b3401630017015f4060d0167405fc079d54020b0017020700a35400ab001700a700b700bb402fd00cf00c3009b006f
theorem cn490 : gSafe mask 38 38 tn490 31419 69984=true := by decide +kernel
noncomputable def tn492 : NCover := tree 0x15006f4026d500bb402dc00ab001700a7402fd00c300cf4020b0017020700a35400fd5014b0037002b5401430017013f013b4013700170133012f003b4055d5401630017015f4060d01674079c05fd0072c071c070d5406bc06cc07ad4019b019701930066c067c064c068c018f018b0187015b001f54018d4012b00170127012354045c011f0017011b5400ef001700eb0040c03fc03ec041d4043c044c042c56d356d700fb5500470043004b550203401ff00170017407cd01f701fb01ef0053004f54038d00df00db00e70057006b
theorem cn492 : gSafe mask 38 38 tn492 54747 209952=true := by decide +kernel
noncomputable def tn493 : NCover := tree 0x15501574007d015b550167405fc079c060c01630017015f50063c062c061d4068d0066c067c064c019b01970193501b301af01eb0072c071c070d55004dc005c04cc04bd013b0050c005c04fc00ed002b4052c00dc00fd006b5500e7500db00df00e300575004f4014d5407cd01fb01f7007fc005c005c080c07bd4010c011c012d0063515b4d5b5c03ed54044c043c042d0107400ef001700eb0040c03fc03ed01170047c005c046d004ac005c049c048d5500bf4033c030d400ab001700a700b700bb4028c020b00170207009b006f
theorem cn493 : gSafe mask 38 38 tn493 124731 209952=true := by decide +kernel
noncomputable def tn494 : NCover := tree 0x18075c075e01d701d701d7
theorem cn494 : gSafe mask 38 38 tn494 194715 209952=true := by decide +kernel
noncomputable def tn499 : NCover := tree 0x15401ad5500430047004b5005350203401ff00170017501fb01f701f301ef004f54038d00db00df00e7005754048c012b001701275400ef001700eb403cc00ef001700eb00f7501170047c005c046d4041d0040c03fc03ec00ef001700eb4042d0113010f006355003b5013b0050c005c04fd012f004dc005c04cd4052c00dc00ac00fd4007d015b50072c071c070d5406cc06bc07ad4019b019f01930066c065c064c068c018f018b0187501835017f01e701670058c005c057c055c01e301df01db
theorem cn499 : gSafe mask 38 38 tn499 15867 1889568=true := by decide +kernel
noncomputable def tn500 : NCover := tree 0x1401e301df01db554056d5501e7017f016701830058c005c057d4018f018b0187501a34019b019701930066c067c064d406bc06cc07ac01cb01c701c3001f0157400fd5404bc013700170133401430017013f013b003b400ad014b0037401ad4018d54011f0017011b01175010b4043c044d400ef001700eb0040c03fc03ec041d00f7400ef001700eb400ef001700eb00f34048c012b0017012754013d407bd5407dc07ec07cc01ff0017001702030053500470043004b4015d500df00db00e300e7
theorem cn500 : gSafe mask 38 38 tn500 645723 1889568=true := by decide +kernel
noncomputable def tn501 : NCover := tree 0x155003f5002b400dc052d003b5004dc005c04cc04bd013b0050c005c04fd015755550066c065c064c019b019f019301a3407ad01b301af0063c062c061c01cb01c701c3401630017015f501674079c05fc060c056c007d55403dd400ef001700eb00f3003bc005c03ad54010300ff00fb003bc005c03ac041d4044c043c042d0047c005c046c045d004ac005c049c048c018d4015d00e74038d00df00db5004b4010c011d004f4014d01ef4080d407cd01f701fb007fc005c005c01ac01e301df01db
theorem cn501 : gSafe mask 38 38 tn501 1275579 1889568=true := by decide +kernel
noncomputable def tn502 : NCover := tree 0x1401e301df01db5500635004ac005c049c048d5400ef001700eb00f3003bc005c03ac03dd5010b4043c044d01074010300ff00fb003bc005c03ad0047c005c046c045d4015d00e7500db00df00e354014d4080d007fc005c005d01f3407dc07ec07bc013d4011c010c012c01ad5400ad0037014b5404ec01430017013f4013700170133012f003b003f4055d5501834059d01e7017f0058c005c057d0072c071c070d501eb406bc06cd4019b019f01930066c065c064c068c018f018b0187015b001f
theorem cn502 : gSafe mask 38 38 tn502 225819 629856=true := by decide +kernel
noncomputable def tn503 : NCover := tree 0x15401ad54013d407bd501f3407ec07dc01ff00170017020300534012d004300475500df00db00e300e700574018d550107400ef001700eb0040c03fc03ed4044c043c042d01170047c005c046d00f7500f3003bc005c03ac00ef001700eb4012b001701270123501574007d015b50058c005c057d01835017f01e7016750063c062c061d4068d0066c065c064c019b019f0193407ad01b301af0072c071c070d003f54052c00dc00ad003b50050c005c04fc04ed012f004dc005c04cc01e301df01db
theorem cn503 : gSafe mask 38 38 tn503 435771 629856=true := by decide +kernel
noncomputable def tn507 : NCover := tree 0x154055d5401630017015f4060d0167405fc079d0072c071c070d501a34019b019701930066c067c064d406bc06cc07ac018f018b0187015b001f5400ad014b0037400ed404ec01430017013f404bc013700170133003f401ad50057500e34036c037c039d500430047004b5005355407ec07dc07cc01ff00170017020301ef004f4018d4048c012b001701275400ef001700eb400ef001700eb00f300f7501170047c005c046d5003bc005c03ac010300ff00fb01075010f0113010b
theorem cn507 : gSafe mask 38 38 tn507 85851 3779136=true := by decide +kernel
noncomputable def tn508 : NCover := tree 0x5006f54020b0017020700a3500bf4030c033d402dc00ab001700a700bb009b
theorem cn508 : gSafe mask 38 38 tn508 1975419 3779136=true := by decide +kernel
noncomputable def tn511 : NCover := tree 0x555400ab001700a700b700bb402fd00cf00c34028c020b00170207009b006f
theorem cn511 : gSafe mask 38 38 tn511 715707 11337408=true := by decide +kernel
noncomputable def tn512 : NCover := tree 0x1555004b4010c011d501ef5407cd01f701fb007fc005c005c080c014c013d00574039d4036c037c038d006350123004ac005c049d550113010f010b5003bc005c03ac010300ff00fb01074011f0017011b0117403dd003bc005c03ad00f3003bc005c03ac01ad400fd5404bc013700170133404ec01430017013f003b5014b0037002b54056d50063c062c061d4068d0066c065c064c019b019f0193407ad01b301af0072c071c070d4060d01674079c05fc01630017015f001f0157
theorem cn512 : gSafe mask 38 38 tn512 6384411 11337408=true := by decide +kernel
noncomputable def tn514 : NCover := tree 0x155001f554059d017f01e701830058c005c057d0072c071c070d0063c062c061d501b301af01eb4068d0066c067c064c019b01970193015b0157550037014b002b400ed4013700170133012f401430017013f013b003f554012b001701270123500f7500f3003bc005c03ac00ef001700eb501170047c005c046d4042d0113010f4041d003bc005c03ac010300ff00fb006354013d0053407bd02035407ec07dc07cc01ff001700174012d004700435500df00db00e300e70057006b
theorem cn514 : gSafe mask 38 38 tn514 2605275 11337408=true := by decide +kernel
noncomputable def tn515 : NCover := tree 0x54026d4020b0017020700a3500bb400ab001700a700b7500c300cf00bf006f
theorem cn515 : gSafe mask 38 38 tn515 8273979 11337408=true := by decide +kernel
noncomputable def tn517 : NCover := tree 0x5006f4026d54033c030c02fd402dc00ab001700a700bb4020b0017020700a3
theorem cn517 : gSafe mask 38 38 tn517 4494843 11337408=true := by decide +kernel
noncomputable def tn518 : NCover := tree 0x155400ed401430017013f013b404bc013700170133400ad0037014b003f4055d001f4056d401630017015f54079c05fc059c060d5407ad01af01b350066c067c064c019b0197019301a30063c062c061c01cb01c701c3401ad54039d00e34037c036c015d500470043004b4013d50203401ff00170017407cd01fb01f701ef0053554011f0017011b0117501074010300ff00fb003bc005c03ad4043c044c042d400ef001700eb400ef001700eb00f300f74012b0017012701230063
theorem cn518 : gSafe mask 38 38 tn518 10163547 11337408=true := by decide +kernel
noncomputable def tn520 : NCover := tree 0x15006b500635403dd403cc00ef001700eb003bc005c03ad501074010300ff00fb003bc005c03ad010b4044c043d0047c005c046c045d004ac005c049c048d554080d007fc005c005d407dc07ec07cc07bc014c013d004b4010c011d00574039d00e34037c036d400fd5401430017013f013b4013700170133012f003b400ad0037014b4055d001f555406cc06bc07ad4019b019f01930066c065c064c068c018f018b01870072c071c070d0058c005c057d5017f01e701670183015b
theorem cn520 : gSafe mask 38 38 tn520 1345563 3779136=true := by decide +kernel
noncomputable def tn521 : NCover := tree 0x5554030c033c02fd00bb400ab001700a700b74028c020b00170207009b006f
theorem cn521 : gSafe mask 38 38 tn521 3235131 3779136=true := by decide +kernel
noncomputable def tn523 : NCover := tree 0x5006f54028c020b00170207500bf4030c033d00bb400ab001700a700b7009b
theorem cn523 : gSafe mask 38 38 tn523 295803 1259712=true := by decide +kernel
noncomputable def tn524 : NCover := tree 0x154055d550063c062c061d50066c067c064c019b0197019301a3501af01b301eb0072c071c070d4060d4079c05fc059c01630017015f015b001f400fd5404bc013700170133404ec01430017013f003b5014b0037002b550057500e34036c037c039d4013d00535401ff00170017407cd01fb01f7020301ef4012d0047004354048c012b0017012754045c011f0017011b54043c044c042d4010300ff00fb003bc005c03ac041d500f3003bc005c03ac00ef001700eb00f70063006b
theorem cn524 : gSafe mask 38 38 tn524 925659 1259712=true := by decide +kernel
noncomputable def tn526 : NCover := tree 0x15006b5006355003bc005c03ad003bc005c03ac03cc03dd5400ef001700eb0040c03fc03ec041d010b4043c044d01170047c005c046d0123004ac005c049d500e7500df00db00e3005754011c010c012d004f501ef4080d007fc005c005d407dc07ec07cc014d5001f4056d401cb01c701c34018f018b0187501eb406cc06bd4019b019701930066c067c064c068d0058c005c057d01834059d01e7017f0157550037014b002b400ed4013700170133012f401430017013f013b003f
theorem cn526 : gSafe mask 38 38 tn526 505755 1259712=true := by decide +kernel
noncomputable def tn527 : NCover := tree 0x5006f4026d500bb402dc00ab001700a7500cf00c300bf4028c020b00170207
theorem cn527 : gSafe mask 38 38 tn527 1135611 1259712=true := by decide +kernel
noncomputable def tn529 : NCover := tree 0x54026d4020b0017020700a3500bf4030c033d402dc00ab001700a700bb006f
theorem cn529 : gSafe mask 38 38 tn529 155835 419904=true := by decide +kernel
noncomputable def tn530 : NCover := tree 0x1555014b0037002b5401430017013f013b4013700170133012f003b003f55401630017015f50167405fc079c060d0072c071c070d0063c062c061d4068d0066c065c064c019b019f0193501af01b301eb015b001f015755500470043004b5407bd5407dc07ec07cc01ff0017001702030053004f54038d00db00df00e7005754012b00170127012354011f0017011b011754044c043c042d0107400ef001700eb0040c03fc03ed00f7400ef001700eb400ef001700eb00f30063006b
theorem cn530 : gSafe mask 38 38 tn530 365787 419904=true := by decide +kernel
noncomputable def tn533 : NCover := tree 0x5401ad6a02230223021f02230223022302239005754037c036c038c039e021f8087c087c087c087d00574039d4036c037c038d5501170047c005c046d50040c03fc03ec00ef001700eb010750113010f010b403dd403cc00ef001700eb003bc005c03ad0123004ac005c049c018d5400ad0037014b400ed4013700170133012f404ec01430017013f003f54056d401cb01c701c34021b021702130063c062c061d4060c083c01630017015f001f5014f01570157
theorem cn533 : gSafe mask 38 38 tn533 39195 419904=true := by decide +kernel
noncomputable def tn534 : NCover := tree 0x16008bc005c089e008bc005c089e808ce0233008bc005c089c08cc022f00170227008bc005c089c022f00170227008bc005c089c022b00170227006f
theorem cn534 : gSafe mask 38 38 tn534 249147 419904=true := by decide +kernel
noncomputable def tn535 : NCover := tree 0x6808ec08ee023b023b808ee023b808fc08ec08ec08ec08ec08ee023b023b0237
theorem cn535 : gSafe mask 38 38 tn535 109179 209952=true := by decide +kernel
noncomputable def tn536 : NCover := tree 0x15006f8022f00170227008bc005c089e008bc005c089c092e024b0093c005c089c092d5003f55012f004dc005c04cd0247013b003b400ad014b003754055c053c055d001f4056d401630017015f5405fd0173024301670183401cb01c701c34018f018b01870086c085c084d550123004ac005c049d5400ef001700eb00f3003bc005c03ac03dd4011f0017011b01175010b4043c044d400ef001700eb0040c03fc03ec041c018d500e74038d00db00df00570223006b
theorem cn536 : gSafe mask 38 38 tn536 179163 209952=true := by decide +kernel
noncomputable def tn537 : NCover := tree 0x18094ea025302538096c094c094c094c094c094c094e025302538094e0253025702530253
theorem cn537 : gSafe mask 38 38 tn537 62523 69984=true := by decide +kernel
noncomputable def tn539 : NCover := tree 0x68082c097e8082e0267020b020b020b020b025fa0263025f025f025f025f025f
theorem cn539 : gSafe mask 38 38 tn539 2907 23328=true := by decide +kernel
end CollatzConjecture.TriplingEightCommonIntervalData
