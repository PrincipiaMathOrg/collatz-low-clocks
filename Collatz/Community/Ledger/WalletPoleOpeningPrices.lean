import Collatz.Community.Ledger.WalletPoleOpenings
import Collatz.Community.Ledger.WalletActualPolePrices
namespace CollatzConjecture.WalletPoleOpeningPrices
open OriginalMarkedOwner (tariff)
private theorem unit {a m} (h : RayPackedStock.Ready a m) (v n k : ℕ) :
    tariff (a+m*v+m*n*k)=a+m*v+m*n*k := by
  rw [show a+m*v+m*n*k=a+m*(v+n*k) by ring]
  obtain ⟨fl,row,nr,_⟩:=h (v+n*k)
  exact WalletLastPivotRank.stock_floor row nr fl
theorem buy_114241740 (k : ℕ) :
    tariff (36256376091976498+40532396646334464*k)<tariff (37252435483017010+41645929731342336*k) := by
  have ow := WalletActualPolePrices.unit_114241740 (31300+34992*k)
  have ow1 : 560751906610+1190155742208*(31300+34992*k)=37252435483017010+41645929731342336*k := by ring
  rw [ow1] at ow
  have gate : RayPackedStock.Ready 1640899378 9663676416 := RayPackedStock.called .of729_548 .of59049_34521 0 15 (by decide +kernel) (by decide +kernel) 346 2048 _ _ (by decide +kernel) (by decide +kernel)
  have donor := unit gate 3751820 4194304 k
  have idt : 1640899378+9663676416*3751820+9663676416*4194304*k=36256376091976498+40532396646334464*k := by ring
  rw [idt] at donor
  rw [donor,ow]
  omega
#print axioms buy_114241740
theorem buy_1521168 (k : ℕ) :
    tariff (48371636309644421938+63107160369505763328*k)<tariff (69812547388719759154+91079648322445688832*k) := by
  have ow := WalletActualPolePrices.unit_1521168 (175974987+229582512*k)
  have ow1 : 301043708722+396718580736*(175974987+229582512*k)=69812547388719759154+91079648322445688832*k := by ring
  rw [ow1] at ow
  have donor := WalletActualPolePrices.unit_237093 (3292092288+4294967296*k)
  have idt : 7892904754+14693280768*(3292092288+4294967296*k)=48371636309644421938+63107160369505763328*k := by ring
  rw [idt] at donor
  rw [donor,ow]
  omega
#print axioms buy_1521168
theorem buy_17829888 (k : ℕ) :
    tariff (968710477100824949554+2019429131824184426496*k)<tariff (1179642712455391002418+2459150504706033598464*k) := by
  have ow := WalletActualPolePrices.unit_17829888 (991166677+2066242608*k)
  have ow1 : 338618999602+1190155742208*(991166677+2066242608*k)=1179642712455391002418+2459150504706033598464*k := by ring
  rw [ow1] at ow
  have donor := WalletActualPolePrices.unit_237093 (65928807350+137438953472*k)
  have idt : 7892904754+14693280768*(65928807350+137438953472*k)=968710477100824949554+2019429131824184426496*k := by ring
  rw [idt] at donor
  rw [donor,ow]
  omega
#print axioms buy_17829888
theorem buy_237093 (k : ℕ) :
    tariff (243505462653950770+346266997912240128*k)<tariff (790740408692588338+1124440102746243072*k) := by
  have ow := WalletActualPolePrices.unit_237093 (53816463+76527504*k)
  have ow1 : 7892904754+14693280768*(53816463+76527504*k)=790740408692588338+1124440102746243072*k := by ring
  rw [ow1] at ow
  have gate : RayPackedStock.Ready 31058500402 41278242816 := RayPackedStock.interior .b41472_31204Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  have donor := unit gate 5899123 8388608 k
  have idt : 31058500402+41278242816*5899123+41278242816*8388608*k=243505462653950770+346266997912240128*k := by ring
  rw [idt] at donor
  rw [donor,ow]
  omega
#print axioms buy_237093
theorem buy_846641625 (k : ℕ) :
    tariff (2608972727763819147058+4038858263648368852992*k)<tariff (4765596746479378661170+7377451514118100795392*k) := by
  have ow := WalletActualPolePrices.unit_846641625 (444908788+688747536*k)
  have ow1 : 7306363146034+10711401679872*(444908788+688747536*k)=4765596746479378661170+7377451514118100795392*k := by ring
  rw [ow1] at ow
  have donor := WalletActualPolePrices.unit_237093 (177562300003+274877906944*k)
  have idt : 7892904754+14693280768*(177562300003+274877906944*k)=2608972727763819147058+4038858263648368852992*k := by ring
  rw [idt] at donor
  rw [donor,ow]
  omega
#print axioms buy_846641625
end CollatzConjecture.WalletPoleOpeningPrices
