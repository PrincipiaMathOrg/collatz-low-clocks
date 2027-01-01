import Collatz.Community.Ledger.Row314Shared54Grants14B00
import Collatz.Community.Ledger.Row314Shared54Grants14B01
import Collatz.Community.Ledger.Row314Shared54Grants14B02
import Collatz.Community.Ledger.Row314Shared54Grants14B03
import Collatz.Community.Ledger.Row314Shared54Grants14B04
import Collatz.Community.Ledger.Row314Shared54Grants14B05
import Collatz.Community.Ledger.Row314Shared54Grants14B06
import Collatz.Community.Ledger.Row314Shared54Grants14B07
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_4388_6561 : Span 4388 6561 := trits (r:=4388) (m:=6561) grant1150 grant1151 grant1152

theorem part_14_2187 : Span 14 2187 := trits (r:=14) (m:=2187) grant1148 grant1149 part_4388_6561

theorem part_743_2187 : Span 743 2187 := trits (r:=743) (m:=2187) grant1147 grant1145 grant1146

theorem part_14_729 : Span 14 729 := trits (r:=14) (m:=729) part_14_2187 part_743_2187 grant5469

theorem part_14_243 : Span 14 243 := trits (r:=14) (m:=243) part_14_729 grant1153 grant1144

theorem part_2282_6561 : Span 2282 6561 := trits (r:=2282) (m:=6561) grant1099 grant1097 grant1098

theorem part_95_2187 : Span 95 2187 := trits (r:=95) (m:=2187) grant1096 part_2282_6561 grant1100

theorem part_824_2187 : Span 824 2187 := trits (r:=824) (m:=2187) grant1102 grant1103 grant1101

theorem part_95_729 : Span 95 729 := trits (r:=95) (m:=729) part_95_2187 part_824_2187 grant1095

theorem part_1067_6561 : Span 1067 6561 := trits (r:=1067) (m:=6561) grant1106 grant1104 grant1105

theorem part_3254_19683 : Span 3254 19683 := trits (r:=3254) (m:=19683) grant1108 grant1109 grant1107

theorem part_16376_19683 : Span 16376 19683 := trits (r:=16376) (m:=19683) grant1111 grant1112 grant1113

theorem part_3254_6561 : Span 3254 6561 := trits (r:=3254) (m:=6561) part_3254_19683 grant1110 part_16376_19683

theorem part_1067_2187 : Span 1067 2187 := trits (r:=1067) (m:=2187) part_1067_6561 part_3254_6561 grant1114

theorem part_338_729 : Span 338 729 := trits (r:=338) (m:=729) grant1115 part_1067_2187 grant5467

theorem part_3497_6561 : Span 3497 6561 := trits (r:=3497) (m:=6561) grant1121 grant1119 grant1120

theorem part_1310_2187 : Span 1310 2187 := trits (r:=1310) (m:=2187) grant1118 part_3497_6561 grant1117

theorem part_12974_19683 : Span 12974 19683 := trits (r:=12974) (m:=19683) grant1123 grant1124 grant1125

theorem part_6413_6561 : Span 6413 6561 := trits (r:=6413) (m:=6561) grant1127 part_12974_19683 grant1126

theorem part_2039_2187 : Span 2039 2187 := trits (r:=2039) (m:=2187) grant1128 grant1122 part_6413_6561

theorem part_581_729 : Span 581 729 := trits (r:=581) (m:=729) grant1116 part_1310_2187 part_2039_2187

theorem part_95_243 : Span 95 243 := trits (r:=95) (m:=243) part_95_729 part_338_729 part_581_729

theorem part_17186_19683 : Span 17186 19683 := trits (r:=17186) (m:=19683) grant1136 grant1134 grant1135

theorem part_4064_6561 : Span 4064 6561 := trits (r:=4064) (m:=6561) grant1137 grant1138 part_17186_19683

theorem part_19373_19683 : Span 19373 19683 := trits (r:=19373) (m:=19683) grant1140 grant1141 grant1142

theorem part_6251_6561 : Span 6251 6561 := trits (r:=6251) (m:=6561) grant1143 grant1139 part_19373_19683

theorem part_1877_2187 : Span 1877 2187 := trits (r:=1877) (m:=2187) grant1133 part_4064_6561 part_6251_6561

theorem part_419_729 : Span 419 729 := trits (r:=419) (m:=729) grant1131 grant1132 part_1877_2187

theorem part_176_243 : Span 176 243 := trits (r:=176) (m:=243) grant1130 part_419_729 grant1129

theorem part_14_81 : Span 14 81 := trits (r:=14) (m:=81) part_14_243 part_95_243 part_176_243

theorem part_41_2187 : Span 41 2187 := trits (r:=41) (m:=2187) grant1160 grant5556 grant5725

theorem part_770_2187 : Span 770 2187 := trits (r:=770) (m:=2187) grant1156 grant1154 grant1155

theorem part_1499_2187 : Span 1499 2187 := trits (r:=1499) (m:=2187) grant1157 grant1158 grant1159

theorem part_41_729 : Span 41 729 := trits (r:=41) (m:=729) part_41_2187 part_770_2187 part_1499_2187

theorem part_2471_6561 : Span 2471 6561 := trits (r:=2471) (m:=6561) grant1162 grant1163 grant1161

theorem part_11219_19683 : Span 11219 19683 := trits (r:=11219) (m:=19683) grant1164 grant1165 grant1166

theorem part_17780_19683 : Span 17780 19683 := trits (r:=17780) (m:=19683) grant1168 grant1169 grant1167

theorem part_4658_6561 : Span 4658 6561 := trits (r:=4658) (m:=6561) grant1170 part_11219_19683 part_17780_19683

theorem part_284_2187 : Span 284 2187 := trits (r:=284) (m:=2187) grant1171 part_2471_6561 part_4658_6561

theorem part_1013_6561 : Span 1013 6561 := trits (r:=1013) (m:=6561) grant1173 grant1174 grant1172

theorem part_9761_19683 : Span 9761 19683 := trits (r:=9761) (m:=19683) grant1176 grant1177 grant1175

theorem part_3200_6561 : Span 3200 6561 := trits (r:=3200) (m:=6561) grant1179 part_9761_19683 grant1178

theorem part_5387_6561 : Span 5387 6561 := trits (r:=5387) (m:=6561) grant1180 grant1181 grant1182

theorem part_1013_2187 : Span 1013 2187 := trits (r:=1013) (m:=2187) part_1013_6561 part_3200_6561 part_5387_6561

theorem part_1742_2187 : Span 1742 2187 := trits (r:=1742) (m:=2187) grant1184 grant1185 grant1183

theorem part_284_729 : Span 284 729 := trits (r:=284) (m:=729) part_284_2187 part_1013_2187 part_1742_2187

theorem part_15836_19683 : Span 15836 19683 := trits (r:=15836) (m:=19683) grant1192 grant1190 grant1191

theorem part_2714_6561 : Span 2714 6561 := trits (r:=2714) (m:=6561) grant1188 grant1189 part_15836_19683

theorem part_527_2187 : Span 527 2187 := trits (r:=527) (m:=2187) grant1187 part_2714_6561 grant1193

theorem part_3443_6561 : Span 3443 6561 := trits (r:=3443) (m:=6561) grant1197 grant1198 grant1196

theorem part_1256_2187 : Span 1256 2187 := trits (r:=1256) (m:=2187) grant1195 part_3443_6561 grant1194

theorem part_527_729 : Span 527 729 := trits (r:=527) (m:=729) part_527_2187 part_1256_2187 grant1186

theorem part_41_243 : Span 41 243 := trits (r:=41) (m:=243) part_41_729 part_284_729 part_527_729

theorem part_2309_19683 : Span 2309 19683 := trits (r:=2309) (m:=19683) grant1228 grant1226 grant1227

theorem part_2309_6561 : Span 2309 6561 := trits (r:=2309) (m:=6561) part_2309_19683 grant1229 grant1225

theorem part_11057_19683 : Span 11057 19683 := trits (r:=11057) (m:=19683) grant1232 grant1230 grant1231

theorem part_4496_6561 : Span 4496 6561 := trits (r:=4496) (m:=6561) grant1234 part_11057_19683 grant1233

theorem part_122_2187 : Span 122 2187 := trits (r:=122) (m:=2187) grant1224 part_2309_6561 part_4496_6561

theorem part_851_6561 : Span 851 6561 := trits (r:=851) (m:=6561) grant1238 grant1239 grant1237

theorem part_5225_6561 : Span 5225 6561 := trits (r:=5225) (m:=6561) grant1236 grant5847 grant1235

theorem part_851_2187 : Span 851 2187 := trits (r:=851) (m:=2187) part_851_6561 grant1240 part_5225_6561

theorem part_54068_59049 : Span 54068 59049 := trits (r:=54068) (m:=59049) grant5957 grant5955 grant5956

theorem part_14702_19683 : Span 14702 19683 := trits (r:=14702) (m:=19683) grant5914 grant5917 part_54068_59049

theorem part_1580_6561 : Span 1580 6561 := trits (r:=1580) (m:=6561) grant5894 grant5822 part_14702_19683

theorem part_10328_19683 : Span 10328 19683 := trits (r:=10328) (m:=19683) grant1244 grant1242 grant1243

theorem part_3767_6561 : Span 3767 6561 := trits (r:=3767) (m:=6561) grant5872 part_10328_19683 grant1241

theorem part_1580_2187 : Span 1580 2187 := trits (r:=1580) (m:=2187) part_1580_6561 part_3767_6561 grant1245

theorem part_122_729 : Span 122 729 := trits (r:=122) (m:=729) part_122_2187 part_851_2187 part_1580_2187

theorem part_365_729 : Span 365 729 := trits (r:=365) (m:=729) grant1247 grant1248 grant1246

theorem part_608_6561 : Span 608 6561 := trits (r:=608) (m:=6561) grant1201 grant1199 grant1200

theorem part_4982_19683 : Span 4982 19683 := trits (r:=4982) (m:=19683) grant1204 grant1205 grant1206

theorem part_11543_19683 : Span 11543 19683 := trits (r:=11543) (m:=19683) grant1208 grant1209 grant1207

theorem part_4982_6561 : Span 4982 6561 := trits (r:=4982) (m:=6561) part_4982_19683 part_11543_19683 grant1203

theorem part_608_2187 : Span 608 2187 := trits (r:=608) (m:=2187) part_608_6561 grant1202 part_4982_6561

theorem part_1337_2187 : Span 1337 2187 := trits (r:=1337) (m:=2187) grant1210 grant1211 grant5568

theorem part_2066_6561 : Span 2066 6561 := trits (r:=2066) (m:=6561) grant1222 grant1223 grant5844

theorem part_4253_19683 : Span 4253 19683 := trits (r:=4253) (m:=19683) grant1213 grant1214 grant1212

theorem part_4253_6561 : Span 4253 6561 := trits (r:=4253) (m:=6561) part_4253_19683 grant1215 grant1216

theorem part_13001_19683 : Span 13001 19683 := trits (r:=13001) (m:=19683) grant1219 grant1220 grant1221

theorem part_6440_6561 : Span 6440 6561 := trits (r:=6440) (m:=6561) grant1218 part_13001_19683 grant1217

theorem part_2066_2187 : Span 2066 2187 := trits (r:=2066) (m:=2187) part_2066_6561 part_4253_6561 part_6440_6561

theorem part_608_729 : Span 608 729 := trits (r:=608) (m:=729) part_608_2187 part_1337_2187 part_2066_2187

theorem part_122_243 : Span 122 243 := trits (r:=122) (m:=243) part_122_729 part_365_729 part_608_729

theorem part_41_81 : Span 41 81 := trits (r:=41) (m:=81) part_41_243 part_122_243 grant1249

theorem part_2255_6561 : Span 2255 6561 := trits (r:=2255) (m:=6561) grant1071 grant1072 grant1073

theorem part_17564_19683 : Span 17564 19683 := trits (r:=17564) (m:=19683) grant1076 grant1074 grant1075

theorem part_4442_6561 : Span 4442 6561 := trits (r:=4442) (m:=6561) grant1077 grant1078 part_17564_19683

theorem part_68_2187 : Span 68 2187 := trits (r:=68) (m:=2187) grant1070 part_2255_6561 part_4442_6561

theorem part_797_2187 : Span 797 2187 := trits (r:=797) (m:=2187) grant1080 grant5280 grant1079

theorem part_68_729 : Span 68 729 := trits (r:=68) (m:=729) part_68_2187 part_797_2187 grant1069

theorem part_14162_19683 : Span 14162 19683 := trits (r:=14162) (m:=19683) grant1083 grant1084 grant1082

theorem part_1040_6561 : Span 1040 6561 := trits (r:=1040) (m:=6561) grant5733 grant1081 part_14162_19683

theorem part_3227_19683 : Span 3227 19683 := trits (r:=3227) (m:=19683) grant1086 grant1087 grant1088

theorem part_9788_19683 : Span 9788 19683 := trits (r:=9788) (m:=19683) grant1090 grant1091 grant1089

theorem part_3227_6561 : Span 3227 6561 := trits (r:=3227) (m:=6561) part_3227_19683 part_9788_19683 grant1085

theorem part_1040_2187 : Span 1040 2187 := trits (r:=1040) (m:=2187) part_1040_6561 part_3227_6561 grant1092

theorem part_311_729 : Span 311 729 := trits (r:=311) (m:=729) grant1094 part_1040_2187 grant1093

theorem part_554_19683 : Span 554 19683 := trits (r:=554) (m:=19683) grant1058 grant1056 grant1057

theorem part_554_6561 : Span 554 6561 := trits (r:=554) (m:=6561) part_554_19683 grant1059 grant1055

theorem part_2741_6561 : Span 2741 6561 := trits (r:=2741) (m:=6561) grant1062 grant1060 grant1061

theorem part_18050_19683 : Span 18050 19683 := trits (r:=18050) (m:=19683) grant1066 grant1067 grant1065

theorem part_4928_6561 : Span 4928 6561 := trits (r:=4928) (m:=6561) grant1063 grant1064 part_18050_19683

theorem part_554_2187 : Span 554 2187 := trits (r:=554) (m:=2187) part_554_6561 part_2741_6561 part_4928_6561

theorem part_2012_2187 : Span 2012 2187 := trits (r:=2012) (m:=2187) grant1053 grant5658 grant1054

theorem part_554_729 : Span 554 729 := trits (r:=554) (m:=729) part_554_2187 grant1068 part_2012_2187

theorem part_68_243 : Span 68 243 := trits (r:=68) (m:=243) part_68_729 part_311_729 part_554_729

theorem part_17645_19683 : Span 17645 19683 := trits (r:=17645) (m:=19683) grant995 grant996 grant994

theorem part_4523_6561 : Span 4523 6561 := trits (r:=4523) (m:=6561) grant997 grant998 part_17645_19683

theorem part_149_2187 : Span 149 2187 := trits (r:=149) (m:=2187) grant993 grant5712 part_4523_6561

theorem part_5252_6561 : Span 5252 6561 := trits (r:=5252) (m:=6561) grant999 grant1000 grant1001

theorem part_878_2187 : Span 878 2187 := trits (r:=878) (m:=2187) grant1002 grant1003 part_5252_6561

theorem part_54095_59049 : Span 54095 59049 := trits (r:=54095) (m:=59049) grant1010 grant1011 grant1012

theorem part_14729_19683 : Span 14729 19683 := trits (r:=14729) (m:=19683) grant1008 grant1009 part_54095_59049

theorem part_1607_6561 : Span 1607 6561 := trits (r:=1607) (m:=6561) grant1013 grant1014 part_14729_19683

theorem part_5981_6561 : Span 5981 6561 := trits (r:=5981) (m:=6561) grant1006 grant1007 grant1005

theorem part_1607_2187 : Span 1607 2187 := trits (r:=1607) (m:=2187) part_1607_6561 grant1004 part_5981_6561

theorem part_149_729 : Span 149 729 := trits (r:=149) (m:=729) part_149_2187 part_878_2187 part_1607_2187

theorem part_2579_19683 : Span 2579 19683 := trits (r:=2579) (m:=19683) grant1033 grant1031 grant1032

theorem part_9140_19683 : Span 9140 19683 := trits (r:=9140) (m:=19683) grant1026 grant1027 grant1025

theorem part_15701_19683 : Span 15701 19683 := trits (r:=15701) (m:=19683) grant1030 grant1028 grant1029

theorem part_2579_6561 : Span 2579 6561 := trits (r:=2579) (m:=6561) part_2579_19683 part_9140_19683 part_15701_19683

theorem part_392_2187 : Span 392 2187 := trits (r:=392) (m:=2187) grant1024 part_2579_6561 grant1023

theorem part_3308_6561 : Span 3308 6561 := trits (r:=3308) (m:=6561) grant1035 grant1036 grant1034

theorem part_5495_19683 : Span 5495 19683 := trits (r:=5495) (m:=19683) grant1038 grant1039 grant1040

theorem part_71105_177147 : Span 71105 177147 := trits (r:=71105) (m:=177147) grant5933 grant6005 grant5934

theorem part_12056_59049 : Span 12056 59049 := trits (r:=12056) (m:=59049) grant6004 part_71105_177147 grant6003

theorem part_12056_19683 : Span 12056 19683 := trits (r:=12056) (m:=19683) part_12056_59049 grant6006 grant5427

theorem part_5495_6561 : Span 5495 6561 := trits (r:=5495) (m:=6561) part_5495_19683 part_12056_19683 grant1037

theorem part_1121_2187 : Span 1121 2187 := trits (r:=1121) (m:=2187) grant1041 part_3308_6561 part_5495_6561

theorem part_8411_19683 : Span 8411 19683 := trits (r:=8411) (m:=19683) grant1020 grant1021 grant1019

theorem part_1850_6561 : Span 1850 6561 := trits (r:=1850) (m:=6561) grant5895 part_8411_19683 grant1018

theorem part_6224_6561 : Span 6224 6561 := trits (r:=6224) (m:=6561) grant1016 grant1017 grant1015

theorem part_1850_2187 : Span 1850 2187 := trits (r:=1850) (m:=2187) part_1850_6561 grant1022 part_6224_6561

theorem part_392_729 : Span 392 729 := trits (r:=392) (m:=729) part_392_2187 part_1121_2187 part_1850_2187

theorem part_1364_2187 : Span 1364 2187 := trits (r:=1364) (m:=2187) grant1043 grant1044 grant1042

theorem part_6467_19683 : Span 6467 19683 := trits (r:=6467) (m:=19683) grant1046 grant1047 grant1048

theorem part_6467_6561 : Span 6467 6561 := trits (r:=6467) (m:=6561) part_6467_19683 grant1049 grant1050

theorem part_2093_2187 : Span 2093 2187 := trits (r:=2093) (m:=2187) grant5673 grant1045 part_6467_6561

theorem part_635_729 : Span 635 729 := trits (r:=635) (m:=729) grant1051 part_1364_2187 part_2093_2187

theorem part_149_243 : Span 149 243 := trits (r:=149) (m:=243) part_149_729 part_392_729 part_635_729

theorem part_68_81 : Span 68 81 := trits (r:=68) (m:=81) part_68_243 part_149_243 grant1052

theorem part_14_27 : Span 14 27 := trits (r:=14) (m:=27) part_14_81 part_41_81 part_68_81

end CollatzConjecture.Row314Shared54Coupons
