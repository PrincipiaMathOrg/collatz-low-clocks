import Collatz.Community.Ledger.Row314Shared54Grants23B00
import Collatz.Community.Ledger.Row314Shared54Grants23B01
import Collatz.Community.Ledger.Row314Shared54Grants23B02
import Collatz.Community.Ledger.Row314Shared54Grants23B03
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_7313_19683 : Span 7313 19683 := trits (r:=7313) (m:=19683) grant1354 grant1355 grant1356

theorem part_752_6561 : Span 752 6561 := trits (r:=752) (m:=6561) grant1353 part_7313_19683 grant1357

theorem part_752_2187 : Span 752 2187 := trits (r:=752) (m:=2187) part_752_6561 grant1358 grant1352

theorem part_23_729 : Span 23 729 := trits (r:=23) (m:=729) grant1360 part_752_2187 grant1359

theorem part_23_243 : Span 23 243 := trits (r:=23) (m:=243) part_23_729 grant1361 grant1351

theorem part_11282_19683 : Span 11282 19683 := trits (r:=11282) (m:=19683) grant1369 grant1367 grant1368

theorem part_4721_6561 : Span 4721 6561 := trits (r:=4721) (m:=6561) grant1366 part_11282_19683 grant5863

theorem part_347_2187 : Span 347 2187 := trits (r:=347) (m:=2187) grant1364 grant1365 part_4721_6561

theorem part_347_729 : Span 347 729 := trits (r:=347) (m:=729) part_347_2187 grant1362 grant1363

theorem part_590_2187 : Span 590 2187 := trits (r:=590) (m:=2187) grant1372 grant1370 grant1371

theorem part_1319_2187 : Span 1319 2187 := trits (r:=1319) (m:=2187) grant1373 grant1374 grant1375

theorem part_590_729 : Span 590 729 := trits (r:=590) (m:=729) part_590_2187 part_1319_2187 grant1376

theorem part_104_243 : Span 104 243 := trits (r:=104) (m:=243) grant1377 part_347_729 part_590_729

theorem part_6260_6561 : Span 6260 6561 := trits (r:=6260) (m:=6561) grant1382 grant1383 grant1384

theorem part_1886_2187 : Span 1886 2187 := trits (r:=1886) (m:=2187) grant1385 grant1381 part_6260_6561

theorem part_428_729 : Span 428 729 := trits (r:=428) (m:=729) grant1379 grant1380 part_1886_2187

theorem part_185_243 : Span 185 243 := trits (r:=185) (m:=243) grant1378 part_428_729 grant1386

theorem part_23_81 : Span 23 81 := trits (r:=23) (m:=81) part_23_243 part_104_243 part_185_243

theorem part_779_6561 : Span 779 6561 := trits (r:=779) (m:=6561) grant1297 grant1295 grant1296

theorem part_779_2187 : Span 779 2187 := trits (r:=779) (m:=2187) part_779_6561 grant1298 grant1299

theorem part_5882_19683 : Span 5882 19683 := trits (r:=5882) (m:=19683) grant1291 grant1289 grant1290

theorem part_5882_6561 : Span 5882 6561 := trits (r:=5882) (m:=6561) part_5882_19683 grant5890 grant1292

theorem part_1508_2187 : Span 1508 2187 := trits (r:=1508) (m:=2187) grant1293 grant1288 part_5882_6561

theorem part_50_729 : Span 50 729 := trits (r:=50) (m:=729) grant1294 part_779_2187 part_1508_2187

theorem part_293_729 : Span 293 729 := trits (r:=293) (m:=729) grant1278 grant1279 grant1280

theorem part_536_2187 : Span 536 2187 := trits (r:=536) (m:=2187) grant1286 grant1284 grant1285

theorem part_6368_6561 : Span 6368 6561 := trits (r:=6368) (m:=6561) grant1283 grant1281 grant1282

theorem part_1994_2187 : Span 1994 2187 := trits (r:=1994) (m:=2187) grant5542 grant5541 part_6368_6561

theorem part_536_729 : Span 536 729 := trits (r:=536) (m:=729) part_536_2187 grant1287 part_1994_2187

theorem part_50_243 : Span 50 243 := trits (r:=50) (m:=243) part_50_729 part_293_729 part_536_729

theorem part_17627_19683 : Span 17627 19683 := trits (r:=17627) (m:=19683) grant1265 grant1266 grant1264

theorem part_4505_6561 : Span 4505 6561 := trits (r:=4505) (m:=6561) grant1262 grant1263 part_17627_19683

theorem part_131_2187 : Span 131 2187 := trits (r:=131) (m:=2187) grant1267 grant1261 part_4505_6561

theorem part_1589_6561 : Span 1589 6561 := trits (r:=1589) (m:=6561) grant1269 grant5813 grant1270

theorem part_1589_2187 : Span 1589 2187 := trits (r:=1589) (m:=2187) part_1589_6561 grant1271 grant1268

theorem part_131_729 : Span 131 729 := trits (r:=131) (m:=729) part_131_2187 grant5470 part_1589_2187

theorem part_374_729 : Span 374 729 := trits (r:=374) (m:=729) grant1273 grant1274 grant1272

theorem part_617_6561 : Span 617 6561 := trits (r:=617) (m:=6561) grant1256 grant1254 grant1255

theorem part_2804_6561 : Span 2804 6561 := trits (r:=2804) (m:=6561) grant1251 grant1252 grant1250

theorem part_617_2187 : Span 617 2187 := trits (r:=617) (m:=2187) part_617_6561 part_2804_6561 grant1253

theorem part_2075_2187 : Span 2075 2187 := trits (r:=2075) (m:=2187) grant1259 grant1260 grant1258

theorem part_617_729 : Span 617 729 := trits (r:=617) (m:=729) part_617_2187 grant1257 part_2075_2187

theorem part_131_243 : Span 131 243 := trits (r:=131) (m:=243) part_131_729 part_374_729 part_617_729

theorem part_212_243 : Span 212 243 := trits (r:=212) (m:=243) grant1277 grant1275 grant1276

theorem part_50_81 : Span 50 81 := trits (r:=50) (m:=81) part_50_243 part_131_243 part_212_243

theorem part_77_6561 : Span 77 6561 := trits (r:=77) (m:=6561) grant5761 grant1308 grant5892

theorem part_2264_6561 : Span 2264 6561 := trits (r:=2264) (m:=6561) grant5900 grant1307 grant1306

theorem part_77_2187 : Span 77 2187 := trits (r:=77) (m:=2187) part_77_6561 part_2264_6561 grant5607

theorem part_806_6561 : Span 806 6561 := trits (r:=806) (m:=6561) grant1310 grant1311 grant1309

theorem part_9554_19683 : Span 9554 19683 := trits (r:=9554) (m:=19683) grant1312 grant1313 grant1314

theorem part_2993_6561 : Span 2993 6561 := trits (r:=2993) (m:=6561) grant1315 part_9554_19683 grant5796

theorem part_5180_6561 : Span 5180 6561 := trits (r:=5180) (m:=6561) grant1316 grant1317 grant1318

theorem part_806_2187 : Span 806 2187 := trits (r:=806) (m:=2187) part_806_6561 part_2993_6561 part_5180_6561

theorem part_1535_6561 : Span 1535 6561 := trits (r:=1535) (m:=6561) grant1305 grant1303 grant1304

theorem part_1535_2187 : Span 1535 2187 := trits (r:=1535) (m:=2187) part_1535_6561 grant1301 grant1302

theorem part_77_729 : Span 77 729 := trits (r:=77) (m:=729) part_77_2187 part_806_2187 part_1535_2187

theorem part_9797_19683 : Span 9797 19683 := trits (r:=9797) (m:=19683) grant1319 grant1320 grant1321

theorem part_3236_6561 : Span 3236 6561 := trits (r:=3236) (m:=6561) grant1323 part_9797_19683 grant1322

theorem part_1049_2187 : Span 1049 2187 := trits (r:=1049) (m:=2187) grant1325 part_3236_6561 grant1324

theorem part_320_729 : Span 320 729 := trits (r:=320) (m:=729) grant1327 part_1049_2187 grant1326

theorem part_77_243 : Span 77 243 := trits (r:=77) (m:=243) part_77_729 part_320_729 grant1300

theorem part_8258_19683 : Span 8258 19683 := trits (r:=8258) (m:=19683) grant1332 grant1330 grant1331

theorem part_1697_6561 : Span 1697 6561 := trits (r:=1697) (m:=6561) grant5806 part_8258_19683 grant1333

theorem part_3884_6561 : Span 3884 6561 := trits (r:=3884) (m:=6561) grant1334 grant1335 grant1336

theorem part_1697_2187 : Span 1697 2187 := trits (r:=1697) (m:=2187) part_1697_6561 part_3884_6561 grant1329

theorem part_239_729 : Span 239 729 := trits (r:=239) (m:=729) grant1337 grant1338 part_1697_2187

theorem part_7286_59049 : Span 7286 59049 := trits (r:=7286) (m:=59049) grant5271 grant5958 grant1345

theorem part_7286_19683 : Span 7286 19683 := trits (r:=7286) (m:=19683) part_7286_59049 grant1343 grant1344

theorem part_725_6561 : Span 725 6561 := trits (r:=725) (m:=6561) grant1342 part_7286_19683 grant1341

theorem part_2912_6561 : Span 2912 6561 := trits (r:=2912) (m:=6561) grant1348 grant1346 grant1347

theorem part_725_2187 : Span 725 2187 := trits (r:=725) (m:=2187) part_725_6561 part_2912_6561 grant1340

theorem part_725_729 : Span 725 729 := trits (r:=725) (m:=729) part_725_2187 grant1349 grant1350

theorem part_239_243 : Span 239 243 := trits (r:=239) (m:=243) part_239_729 grant1339 part_725_729

theorem part_77_81 : Span 77 81 := trits (r:=77) (m:=81) part_77_243 grant1328 part_239_243

theorem part_23_27 : Span 23 27 := trits (r:=23) (m:=27) part_23_81 part_50_81 part_77_81

end CollatzConjecture.Row314Shared54Coupons
