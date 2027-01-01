import Collatz.Community.Ledger.Row314Gate20LastTwo
import Collatz.Community.Ledger.Row314Gate20CollisionPack43Group6
import Collatz.Community.Ledger.Row314Gate20CollisionPack44
import Collatz.Community.Ledger.Row314Gate20CollisionPack45
import Collatz.Community.Ledger.Row314Gate20CollisionPack46
import Collatz.Community.Ledger.Row314Gate20CollisionPack47
import Collatz.Community.Ledger.Row314Gate20CollisionPack48
import Collatz.Community.Ledger.Row314Gate20CollisionPack49

namespace CollatzConjecture.Row314Gate20FirstLastHull
open Row314Gate20Coverage (On branch)
open Row314Gate20Shards
open Row314BoardOriginalRemaining (Family Required)
open Row314CommonRank (Below)
open Row314CrossedFloorBatchCriterion (weight)
open ThreeLowPairRank (Q)
set_option maxRecDepth 95000
set_option maxHeartbeats 100000000
private theorem settled : On 8 179 := (branch (branch (branch (branch (branch (branch (branch (branch shard1229 shard1230) shard1231) (branch (branch shard1232 shard1233) (branch shard1234 shard1235))) (branch (branch shard1236 shard1237) (branch shard1238 (branch (branch shard1239 shard1240) shard1241)))) (branch (branch (branch (branch shard1242 shard1243) shard1244) (branch (branch shard1245 shard1246) (branch shard1247 shard1248))) (branch (branch shard1249 (branch shard1250 shard1251)) (branch (branch (branch shard1252 shard1253) shard1254) shard1255)))) (branch (branch (branch (branch shard1256 shard1257) shard1258) (branch (branch (branch shard1259 shard1260) (branch shard1261 shard1262)) (branch shard1263 (branch shard1264 shard1265)))) (branch (branch (branch shard1266 shard1267) (branch shard1268 shard1269)) (branch (branch shard1270 shard1271) (branch shard1272 shard1273))))) (branch (branch (branch (branch shard1274 (branch shard1275 shard1276)) (branch (branch (branch shard1277 shard1278) shard1279) (branch shard1280 (branch shard1281 shard1282)))) (branch (branch shard1283 shard1284) (branch (branch shard1285 (branch shard1286 shard1287)) shard1288))) (branch (branch (branch (branch shard1289 shard1290) (branch (branch shard1291 shard1292) shard1293)) (branch (branch (branch shard1294 shard1295) shard1296) (branch (branch shard1297 (branch shard1298 shard1299)) (branch (branch shard1300 shard1301) shard1302)))) (branch (branch (branch (branch shard1303 shard1304) shard1305) shard1306) (branch (branch (branch shard1307 shard1308) shard1309) (branch (branch (branch shard1310 shard1311) shard1312) shard1313)))))) (branch (branch (branch (branch (branch (branch (branch shard1314 shard1315) shard1316) shard1317) (branch (branch shard1318 shard1319) (branch shard1320 shard1321))) (branch (branch (branch (branch (branch shard1322 shard1323) shard1324) (branch (branch shard1325 (branch (branch shard1326 shard1327) shard1328)) shard1329)) (branch (branch (branch shard1330 shard1331) shard1332) shard1333)) (branch (branch shard1334 shard1335) (branch shard1336 shard1337)))) (branch (branch (branch shard1338 (branch shard1339 shard1340)) (branch shard1341 (branch shard1342 shard1343))) (branch (branch shard1344 shard1345) (branch shard1346 shard1347)))) (branch (branch (branch (branch shard1348 (branch shard1349 shard1350)) (branch (branch shard1351 (branch shard1352 shard1353)) (branch (branch (branch shard1354 shard1355) shard1356) (branch shard1357 (branch shard1358 shard1359))))) (branch (branch (branch shard1360 shard1361) (branch shard1362 shard1363)) (branch (branch shard1364 shard1365) (branch shard1366 shard1367)))) (branch (branch (branch shard1368 shard1369) (branch (branch (branch shard1370 (branch (branch shard1371 shard1372) shard1373)) (branch shard1374 (branch shard1375 shard1376))) shard1377)) shard1378))))

theorem supports (v : ℕ) :
    Row314CertifiedBudgetRank.Supports weight (79199468810002+112717121716224*v)
      (weight (79199468810002+112717121716224*v)) := by
  have e : 79199468810002+112717121716224*v =
      385543859986+440301256704*(179+256*v) := by omega
  rw [e]
  exact Row314Gate20PaidOn.supports settled (179+256*v) (by omega)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Required P (137499077795+195689447424*v) := by
  intro _ _ _ _ below
  change Below weight P (82+288*(2*(137499077795+195689447424*v))) at below
  change Q P (82+288*(2*(137499077795+195689447424*v)))
  have e : 82+288*(2*(137499077795+195689447424*v)) =
      79199468810002+112717121716224*v := by omega
  rw [e] at below ⊢
  exact supports v P inv below

theorem family_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P 19 ↔ ∀ v : ℕ, Required P (18250820771+24461180928*v) := by
  rw [Row314Gate20LastTwo.family_iff inv]
  exact ⟨And.left,fun h => ⟨h,paid inv⟩⟩

#print axioms supports
#print axioms family_iff
end CollatzConjecture.Row314Gate20FirstLastHull
