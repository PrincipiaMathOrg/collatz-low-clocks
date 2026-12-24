import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece150 : Tally (H (L 55751969) (T (H (L 7636801) (L 43723177) (L 41396081)) (H (L 41396081) (L 7636801) (L 43723177))) (T (H (L 426081) (L 10947177) (T (H (L 3605092) (L 3605090) (L 5276932)) (H (L 5276932) (L 3605092) (L 3605090)))) (H (L 72456969) (L 426081) (L 10947177)))) 60 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece151 : Tally (H (T (H (L 68393737) (L 426081) (L 10947177)) (H (L 10947177) (L 75843657) (L 426081))) (L 58734585) (L 60701145)) 636 1152 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece152 : Tally (H (L 53555977) (T (T (L 26777985) (L 26777985)) (L 26777985)) (T (T (L 13077617) (H (L 426081) (L 10947177) (L 29432841))) (T (H (L 29432841) (L 426081) (L 10947177)) (H (L 10947177) (L 29432841) (L 426081))))) 348 576 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece153 : Tally (L 50802793) 156 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece154 : Tally (L 51491089) 252 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece155 : Tally (L 4457529) 540 864 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece156 : Tally (T (H (L 1606017) (T (H (L 1474913) (L 3474249) (L 1540465)) (H (L 1540465) (L 1474913) (L 3474249))) (L 1671569)) (H (L 1671569) (L 1606017) (T (H (L 3474249) (L 1540465) (L 1474913)) (H (L 1474913) (L 3474249) (L 1540465))))) 828 3456 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece157 : Tally (T (H (T (H (L 3474249) (L 1540465) (L 1474913)) (H (L 1474913) (L 3474249) (L 1540465))) (L 1671569) (L 1606017)) (H (L 1606017) (T (H (L 1540465) (L 1474913) (L 3474249)) (H (L 3474249) (L 1540465) (L 1474913))) (L 1671569))) 2556 3456 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece158 : Tally (T (L 58406825) (T (L 64503161) (L 13077617))) 1692 1728 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s22 : Tally s22 60 96 52 :=
  (tally_three (a:=60) (s:=96) (tally_two (a:=60) (s:=288) (tally_two (a:=60) (s:=576) piece150 piece151) piece152) piece153 (tally_three (a:=252) (s:=288) piece154 piece155 (tally_two (a:=828) (s:=864) (tally_two (a:=828) (s:=1728) piece156 piece157) piece158)))

theorem tally_s23 : Tally s23 28 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s24 : Tally s24 76 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s25 : Tally s25 124 144 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece159 : Tally (H (L 11209386) (L 6194658) (T (H (L 3867561) (L 3802010) (L 3933113)) (L 9393769))) 44 41472 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece160 : Tally (H (L 819394) (L 589962) (L 17666257)) 13868 41472 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece161 : Tally (H (L 721065) (T (H (L 1016049) (L 950497) (T (H (L 6325761) (L 6260209) (L 6391314)) (H (L 6391314) (L 6325761) (L 6260209)))) (H (L 91196297) (L 1016049) (L 950497))) (L 458938)) 27692 41472 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece162 : Tally (H (L 31497729) (L 31497729) (L 31497729)) 6956 13824 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece163 : Tally (H (L 28908425) (L 29690954) (L 30416122)) 2348 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece164 : Tally (H (L 2654850) (L 7570065) (L 30807353)) 4652 6912 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece165 : Tally (H (L 7570065) (L 30807353) (L 2654850)) 1196 6912 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece166 : Tally (H (H (L 17666257) (L 819394) (L 589962)) (H (L 458938) (L 721065) (T (H (L 480978) (L 1016049) (L 950497)) (L 49383129))) (H (L 11209386) (L 6194658) (T (L 49383129) (H (L 3802010) (L 3933113) (L 3867561))))) 3500 13824 12 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece167 : Tally (H (L 83087153) (H (L 589962) (L 17666257) (L 819394)) (L 31642005)) 10412 13824 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece168 : Tally (H (L 30416122) (L 28908425) (L 29690954)) 5804 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece169 : Tally (H (L 27269625) (L 27269625) (L 27269625)) 620 2304 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece170 : Tally (H (L 458938) (L 721065) (T (H (L 950497) (T (L 92297209) (H (L 6260209) (L 6391314) (L 6325761))) (L 1016049)) (H (L 1016049) (L 950497) (T (H (L 6325761) (L 6260209) (L 6391314)) (H (L 6391314) (L 6325761) (L 6260209)))))) 1772 41472 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece171 : Tally (H (L 11209386) (L 6194658) (T (H (L 3802010) (L 3933113) (L 3867561)) (H (L 3867561) (L 3802010) (L 3933113)))) 15596 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece172 : Tally (H (L 819394) (L 589962) (L 17666257)) 29420 41472 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece173 : Tally (H (H (L 589962) (L 17666257) (L 819394)) (H (T (L 89445697) (H (T (L 92146569) (L 92559417)) (L 1016049) (L 950497))) (L 458938) (L 721065)) (L 10244425)) 8684 13824 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece174 : Tally (H (L 29690954) (L 30416122) (L 28908425)) 4076 6912 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece175 : Tally (H (L 7570065) (L 30807353) (L 2654850)) 6380 6912 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece176 : Tally (T (L 36807447) (H (L 70894481) (L 75548675) (L 2654850))) 332 3456 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece177 : Tally (L 2654850) 2060 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece178 : Tally (L 7570065) 8972 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece179 : Tally (H (T (H (L 8062890) (L 8193993) (L 8128441)) (H (L 8128441) (L 8062890) (L 8193993))) (T (H (L 3670907) (L 3736459) (L 50147273)) (H (T (L 50147273) (H (L 11832129) (L 11897681) (L 11963234))) (L 3670907) (L 3736459))) (L 2851505)) 15884 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece180 : Tally (H (L 2851505) (T (L 89707911) (H (L 8062890) (L 8193993) (L 8128441))) (T (H (L 3736459) (T (H (L 11832129) (L 11897681) (L 11963234)) (L 23697041)) (L 3670907)) (L 23697047))) 36620 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece181 : Tally (L 2851505) 5516 124416 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece182 : Tally (T (H (L 8128441) (L 8062890) (L 8193993)) (H (L 8193993) (L 8128441) (L 8062890))) 46988 124416 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece183 : Tally (T (H (T (H (L 11832129) (L 11897681) (L 11963234)) (H (L 11963234) (L 11832129) (L 11897681))) (L 3670907) (L 3736459)) (H (L 3736459) (T (H (L 11897681) (L 11963234) (L 11832129)) (H (L 11832129) (L 11897681) (L 11963234))) (L 3670907))) 88460 124416 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece184 : Tally (H (T (H (L 3736459) (T (L 92231657) (L 23697041)) (L 3670907)) (H (L 3670907) (L 3736459) (T (H (L 11832129) (L 11897681) (L 11963234)) (L 23697041)))) (L 2851505) (T (H (L 8062890) (L 8193993) (L 8128441)) (H (L 8128441) (L 8062890) (L 8193993)))) 26252 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece185 : Tally (L 2654850) 12428 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece186 : Tally (L 7570065) 19340 20736 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece187 : Tally (H (L 589962) (T (H (L 2917057) (L 2917057) (L 4391977)) (H (L 4391977) (L 2917057) (L 2917057))) (L 819394)) 908 41472 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece188 : Tally (H (T (H (L 950497) (L 2917057) (L 1016049)) (H (L 1016049) (L 950497) (L 2917057))) (L 458938) (L 721065)) 14732 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece189 : Tally (H (T (H (L 3802010) (L 3933113) (L 3867561)) (H (L 3867561) (L 3802010) (L 3933113))) (L 11209386) (L 6194658)) 28556 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece190 : Tally (H (L 11209386) (L 6194658) (T (L 89773458) (H (L 3802010) (L 3933113) (L 3867561)))) 7820 41472 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece191 : Tally (H (L 819394) (L 589962) (T (H (L 2917057) (L 4391977) (L 2917057)) (H (L 2917057) (L 2917057) (L 4391977)))) 21644 41472 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece192 : Tally (H (L 721065) (T (H (L 2917057) (L 1016049) (L 950497)) (H (L 950497) (L 2917057) (L 1016049))) (L 458938)) 35468 41472 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece193 : Tally (H (L 721065) (T (H (L 1016049) (L 950497) (L 2917057)) (L 3528247)) (L 458938)) 4364 41472 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece194 : Tally (H (L 6194658) (T (H (L 3867561) (L 3802010) (L 3933113)) (H (L 3933113) (L 3867561) (L 3802010))) (L 11209386)) 18188 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece195 : Tally (H (L 589962) (T (H (L 4391977) (L 2917057) (L 2917057)) (L 90592863)) (L 819394)) 32012 41472 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece196 : Tally (H (T (H (L 2917057) (L 4391977) (L 2917057)) (H (L 2917057) (L 2917057) (L 4391977))) (L 819394) (L 589962)) 11276 41472 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece197 : Tally (H (L 458938) (L 721065) (T (H (L 950497) (L 2917057) (L 1016049)) (H (L 1016049) (L 950497) (L 92067778)))) 25100 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece198 : Tally (H (L 11209386) (L 6194658) (T (H (L 3802010) (L 3933113) (L 3867561)) (H (L 3867561) (L 3802010) (L 3933113)))) 38924 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece199 : Tally (T (L 36807447) (H (T (H (L 46896562) (L 589962) (L 46896562)) (L 46705794)) (L 77114185) (T (H (L 721065) (L 87699089) (L 458938)) (L 46705794)))) 2636 3456 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece200 : Tally (L 55489761) 1484 1728 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece201 : Tally (H (L 38020153) (T (H (L 86233649) (L 18157897) (L 6948507)) (H (L 6948507) (T (L 23631490) (H (L 24024801) (L 23959249) (L 24155905))) (L 18157897))) (L 32769)) 140 6912 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece202 : Tally (L 9210049) 2444 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece203 : Tally (T (H (L 4326426) (L 23172627) (L 3310369)) (H (L 3310369) (L 4326426) (L 23172627))) 9356 20736 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece204 : Tally (T (H (L 23008747) (H (L 23008746) (L 23008746) (L 9898345)) (L 23008746)) (H (L 14192001) (T (L 23631491) (H (L 7079609) (L 7014060) (L 7145161))) (T (H (L 9898345) (L 11701025) (L 91789001)) (H (T (L 33363657) (L 33136531)) (L 23631490) (L 23631491))))) 16268 20736 13 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece205 : Tally (H (T (H (L 4818065) (L 2982610) (L 3048164)) (L 84157089)) (L 4162545) (L 229425)) 4748 6912 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece206 : Tally (H (L 4162545) (L 229425) (T (H (L 2982610) (L 3048164) (L 4818065)) (H (L 4818065) (L 2982610) (L 3048164)))) 1292 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece207 : Tally (H (L 32769) (T (L 38020153) (H (L 14355881) (L 11274937) (L 18092345))) (T (H (L 18157897) (L 6948507) (T (L 49196771) (H (L 24155905) (L 24024801) (L 23959249)))) (H (T (L 49196775) (H (L 23959249) (L 24155905) (L 24024801))) (L 18157897) (L 6948507)))) 3596 6912 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece208 : Tally (H (L 14192001) (T (H (L 7145161) (L 7079609) (L 7014060)) (H (L 7014060) (L 7145161) (L 7079609))) (T (H (L 11701025) (L 33363657) (L 9898345)) (L 33136535))) 5900 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece209 : Tally (H (T (L 33136531) (H (L 33363657) (L 9898345) (L 11701025))) (L 14192001) (T (H (L 7079609) (L 7014060) (L 7145161)) (H (L 7145161) (L 7079609) (L 7014060)))) 26636 41472 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece210 : Tally (L 9210049) 12812 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece211 : Tally (T (H (L 23172627) (L 3310369) (L 4326426)) (H (L 4326426) (L 23172627) (L 3310369))) 19724 20736 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece212 : Tally (H (T (H (L 38408049) (L 21955394) (L 21955394)) (H (L 21955394) (L 38408049) (L 21955394))) (T (H (L 69714551) (L 32769) (L 41750593)) (H (L 41750593) (L 76794161) (L 32769))) (L 60990129)) 716 1152 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece213 : Tally (H (L 229425) (T (H (L 2982610) (L 3048164) (L 4818065)) (H (L 4818065) (L 2982610) (L 3048164))) (L 4162545)) 428 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece214 : Tally (H (L 7800682) (H (L 7800682) (T (L 7800683) (L 7800683)) (L 7800683)) (L 32769)) 2732 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece215 : Tally (L 9210049) 5036 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece216 : Tally (T (H (L 47295763) (L 3310369) (L 4326426)) (H (L 4326426) (L 47295763) (L 3310369))) 11948 20736 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece217 : Tally (H (L 86725291) (L 14192001) (T (L 89937339) (L 90723963))) 18860 41472 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece218 : Tally (T (H (L 7079609) (L 7014060) (L 7145161)) (H (L 7145161) (L 7079609) (L 7014060))) 39596 124416 4 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece219 : Tally (T (H (T (H (L 11766577) (L 18551211) (L 12028785)) (L 92476289)) (L 9898345) (L 11701025)) (H (L 11701025) (T (H (L 18551211) (L 12028785) (L 11766577)) (H (L 11766577) (L 18551211) (L 12028785))) (L 9898345))) 81068 124416 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece220 : Tally (L 89281817) 122540 124416 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece221 : Tally (T (L 9374354) (L 31596058)) 1580 20736 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece222 : Tally (T (L 82907057) (H (L 9374354) (L 9374355) (H (L 9374355) (L 9374354) (T (T (H (L 11766577) (L 50475033) (L 12028785)) (H (L 12028785) (L 11766577) (L 50475033))) (T (H (L 18551211) (L 12028785) (L 11766577)) (H (L 11766577) (L 18551211) (L 12028785))))))) 8492 20736 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece223 : Tally (L 9210049) 15404 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece224 : Tally (H (L 4162545) (L 229425) (T (L 31596058) (L 9374354))) 3884 6912 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece225 : Tally (H (L 32769) (L 7800682) (H (L 7800683) (L 7800682) (T (L 9374354) (L 31596058)))) 6188 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece226 : Tally (T (H (H (L 32769) (L 7800682) (L 10227866)) (H (L 70520801) (L 10227866) (L 10227866)) (H (L 229425) (L 10227866) (L 10227866))) (H (H (L 21005586) (L 21005586) (L 229425)) (H (L 71339321) (L 32769) (L 80285761)) (H (L 21005586) (L 77434737) (L 21005586)))) 1004 1152 16 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece227 : Tally (H (L 1999329) (L 1868225) (L 1769897)) 236 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s26 : Tally s26 44 96 333 :=
  (tally_three (a:=44) (s:=96) (tally_two (a:=44) (s:=288) (tally_two (a:=44) (s:=576) (tally_two (a:=44) (s:=1152) (tally_three (a:=44) (s:=2304) (tally_two (a:=44) (s:=6912) (tally_three (a:=44) (s:=13824) piece159 piece160 piece161) piece162) piece163 piece164) (tally_three (a:=1196) (s:=2304) piece165 (tally_two (a:=3500) (s:=6912) piece166 piece167) piece168)) (tally_two (a:=620) (s:=1152) piece169 (tally_three (a:=1772) (s:=2304) (tally_two (a:=1772) (s:=6912) (tally_three (a:=1772) (s:=13824) piece170 piece171 piece172) piece173) piece174 piece175))) (tally_three (a:=332) (s:=576) (tally_two (a:=332) (s:=1728) piece176 (tally_two (a:=2060) (s:=3456) (tally_three (a:=2060) (s:=6912) piece177 piece178 (tally_two (a:=15884) (s:=20736) piece179 piece180)) (tally_three (a:=5516) (s:=6912) (tally_two (a:=5516) (s:=20736) (tally_three (a:=5516) (s:=41472) piece181 piece182 piece183) piece184) piece185 piece186))) (tally_two (a:=908) (s:=1728) (tally_two (a:=908) (s:=3456) (tally_two (a:=908) (s:=6912) (tally_three (a:=908) (s:=13824) piece187 piece188 piece189) (tally_three (a:=7820) (s:=13824) piece190 piece191 piece192)) (tally_two (a:=4364) (s:=6912) (tally_three (a:=4364) (s:=13824) piece193 piece194 piece195) (tally_three (a:=11276) (s:=13824) piece196 piece197 piece198))) piece199) piece200)) (tally_two (a:=140) (s:=288) (tally_two (a:=140) (s:=576) (tally_two (a:=140) (s:=1152) (tally_three (a:=140) (s:=2304) piece201 (tally_three (a:=2444) (s:=6912) piece202 piece203 piece204) piece205) (tally_three (a:=1292) (s:=2304) piece206 piece207 (tally_three (a:=5900) (s:=6912) (tally_two (a:=5900) (s:=20736) piece208 piece209) piece210 piece211))) piece212) (tally_two (a:=428) (s:=576) (tally_two (a:=428) (s:=1152) (tally_three (a:=428) (s:=2304) piece213 piece214 (tally_three (a:=5036) (s:=6912) piece215 piece216 (tally_two (a:=18860) (s:=20736) piece217 (tally_three (a:=39596) (s:=41472) piece218 piece219 piece220)))) (tally_three (a:=1580) (s:=2304) (tally_three (a:=1580) (s:=6912) piece221 piece222 piece223) piece224 piece225)) piece226)) piece227)

private theorem piece228 : Tally (L 50606137) 92 288 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece229 : Tally (L 35099113) 188 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece230 : Tally (T (H (L 28515113) (L 29236185) (T (H (L 17968465) (L 819394) (L 589962)) (L 5571914))) (H (T (H (L 589962) (L 17968465) (L 819394)) (L 5571913)) (L 28515113) (L 29236185))) 1340 3456 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece231 : Tally (T (H (L 7570065) (L 74782009) (L 2654850)) (H (L 2654850) (L 7570065) (T (H (T (L 5571914) (H (L 8062890) (L 8193993) (L 8128441))) (T (H (L 3736459) (L 49885065) (L 3670907)) (L 5571914)) (L 2851505)) (L 5571914)))) 2492 3456 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece232 : Tally (T (H (L 2654850) (L 7570065) (T (H (T (H (L 3736459) (L 49885065) (L 3670907)) (L 33234857)) (L 2851505) (T (H (L 8062890) (L 8193993) (L 8128441)) (L 33234857))) (L 5571913))) (L 5571913)) 764 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece233 : Tally (L 35099113) 1916 3456 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece234 : Tally (T (H (L 29236185) (T (H (L 819394) (L 589962) (T (L 33234857) (H (L 49655633) (L 49655633) (L 4391977)))) (L 5571913)) (L 28515113)) (H (L 5571913) (L 5571913) (L 5571913))) 3068 3456 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece235 : Tally (H (L 53785409) (T (L 35889713) (T (L 13077617) (H (L 72853641) (L 45460306) (L 45460306)))) (T (T (H (L 69379361) (L 2654850) (L 7570065)) (L 13077617)) (L 35889713))) 476 576 8 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece236 : Tally (T (T (H (L 28121802) (L 30645553) (L 29563945)) (H (L 29563945) (L 28121802) (L 30645553))) (T (L 13077617) (H (L 28121802) (L 30645553) (L 29563945)))) 284 1728 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece237 : Tally (L 54473705) 860 1728 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece238 : Tally (T (T (H (L 28580665) (L 29367289) (L 32769)) (H (L 32769) (L 28580665) (L 29367289))) (T (H (L 29367289) (L 32769) (L 28580665)) (L 13077617))) 1436 1728 10 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece239 : Tally (H (H (L 13995347) (L 13995346) (L 46804123)) (L 32769) (L 13995346)) 572 6912 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece240 : Tally (H (T (H (L 3310369) (L 4326426) (L 23369283)) (H (L 23369283) (L 3310369) (L 4326426))) (T (H (L 32153249) (T (L 89576801) (L 90527305)) (L 32907099)) (L 84758729)) (L 9210049)) 2876 6912 6 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece241 : Tally (H (L 4162545) (L 229425) (T (H (L 2982610) (L 3048164) (L 4818065)) (H (L 4818065) (L 2982610) (L 3048164)))) 5180 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece242 : Tally (H (L 229425) (T (H (L 4818065) (L 2982610) (L 3048164)) (H (L 3048164) (L 4818065) (L 2982610))) (L 4162545)) 1724 6912 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece243 : Tally (H (L 13995346) (H (L 46804123) (L 13995347) (L 13995346)) (L 32769)) 4028 6912 5 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece244 : Tally (L 9210049) 6332 20736 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece245 : Tally (T (H (L 4326426) (L 23369283) (L 3310369)) (H (L 3310369) (L 4326426) (L 23369283))) 13244 20736 2 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece246 : Tally (T (H (T (H (L 7014060) (L 7145161) (L 7079609)) (L 90199545)) (L 32907099) (L 32153249)) (H (L 32153249) (T (H (L 7145161) (L 7079609) (L 7014060)) (H (L 7014060) (L 7145161) (L 7079609))) (L 32907099))) 20156 20736 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece247 : Tally (H (L 57587425) (T (H (L 32769) (L 13733138) (L 13733138)) (H (L 13733138) (L 32769) (L 13733138))) (T (H (L 13733138) (L 4162545) (L 229425)) (H (L 229425) (L 13733138) (L 4162545)))) 1148 1152 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s27 : Tally s27 92 96 115 :=
  (tally_three (a:=92) (s:=96) piece228 (tally_two (a:=188) (s:=288) (tally_two (a:=188) (s:=576) (tally_three (a:=188) (s:=1152) piece229 piece230 piece231) (tally_three (a:=764) (s:=1152) piece232 piece233 piece234)) piece235) (tally_two (a:=284) (s:=288) (tally_three (a:=284) (s:=576) piece236 piece237 piece238) (tally_two (a:=572) (s:=576) (tally_two (a:=572) (s:=1152) (tally_three (a:=572) (s:=2304) piece239 piece240 piece241) (tally_three (a:=1724) (s:=2304) piece242 piece243 (tally_three (a:=6332) (s:=6912) piece244 piece245 piece246))) piece247)))

#print axioms tally_s27

end CollatzConjecture.TriplingJoint214PartialCountBinder
