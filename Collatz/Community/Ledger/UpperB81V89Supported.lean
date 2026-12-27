import Collatz.Community.Ledger.UpperB81V89T0
import Collatz.Community.Ledger.UpperB81V89T1
import Collatz.Community.Ledger.UpperB81V89T2
import Collatz.Community.Ledger.UpperB81V89T3
import Collatz.Community.Ledger.UpperB81V89T4
import Collatz.Community.Ledger.UpperB81V89T5
import Collatz.Community.Ledger.UpperB81V89T6
import Collatz.Community.Ledger.UpperB81V89T7
import Collatz.Community.Ledger.UpperB81V89T8
import Collatz.Community.Ledger.UpperB81V89T9
import Collatz.Community.Ledger.UpperB81V89T10
import Collatz.Community.Ledger.UpperB81V89T11
import Collatz.Community.Ledger.UpperB81V89T12
import Collatz.Community.Ledger.UpperB81V89T13

/-! Original-price support on the upper H16 b81_42 gate-28 buyer for v = 89 mod 256:
`NativeProfileFlow.Supported (3262650918149458+4874877920083968*(89+256*w))` for every `w`.
Certificate: kelvinleung's row 0 of n-74c9e67115 (770 helpers of `UpperB81V89Pool`, no tag-R
helper needed), re-derived as a 5291-leaf binary forest of depth 56 whose subtrees are checked in
`UpperB81V89T*`; this file joins them and applies `NativeProfileFlow.assemble`. -/
namespace CollatzConjecture.UpperB81V89
open NativeUpperPathAPI (Wallet upper value)
open Row314BinaryJoin (Result)
open UpperB81V89Pool (forms buyer eligible)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem join {H X Y : ℕ → Prop} {r h : ℕ} (l : Result H X Y r (2^(h+1)))
    (u : Result H X Y (r+2^h) (2^(h+1))) : Result H X Y r (2^h) := by
  apply Row314BinaryJoin.fork
  · simpa only [pow_succ,Nat.mul_comm _ 2] using l
  · simpa only [pow_succ,Nat.mul_comm _ 2] using u

theorem graph {P H : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ x, H x → Wallet forms.toArray P x) :
    Result H (fun z => P (value buyer z)) (fun z => P (value (upper buyer) z)) 0 (2^0) :=
  (join (r:=0) (h:=0) (join (r:=0) (h:=1) (join (r:=0) (h:=2) (join (r:=0) (h:=3) (join (r:=0) (h:=4) (join (r:=0) (h:=5) (join (r:=0) (h:=6) (join (r:=0) (h:=7) (NativeUpperPathAPI.sound inv fund UpperB81V89T4.p0_8) (join (r:=128) (h:=8) (NativeUpperPathAPI.sound inv fund UpperB81V89T4.p128_9) (join (r:=384) (h:=9) (join (r:=384) (h:=10) (join (r:=384) (h:=11) (NativeUpperPathAPI.sound inv fund UpperB81V89T5.p384_12) (join (r:=2432) (h:=12) (NativeUpperPathAPI.sound inv fund UpperB81V89T7.p2432_13) (join (r:=6528) (h:=13) (join (r:=6528) (h:=14) (NativeUpperPathAPI.sound inv fund UpperB81V89T9.p6528_15) (join (r:=22912) (h:=15) (NativeUpperPathAPI.sound inv fund UpperB81V89T10.p22912_16) (NativeUpperPathAPI.sound inv fund UpperB81V89T10.p55680_16))) (NativeUpperPathAPI.sound inv fund UpperB81V89T8.p14720_14)))) (join (r:=1408) (h:=11) (join (r:=1408) (h:=12) (NativeUpperPathAPI.sound inv fund UpperB81V89T7.p1408_13) (NativeUpperPathAPI.sound inv fund UpperB81V89T7.p5504_13)) (join (r:=3456) (h:=12) (NativeUpperPathAPI.sound inv fund UpperB81V89T7.p3456_13) (join (r:=7552) (h:=13) (NativeUpperPathAPI.sound inv fund UpperB81V89T8.p7552_14) (NativeUpperPathAPI.sound inv fund UpperB81V89T8.p15744_14))))) (NativeUpperPathAPI.sound inv fund UpperB81V89T5.p896_10)))) (NativeUpperPathAPI.sound inv fund UpperB81V89T3.p64_7)) (NativeUpperPathAPI.sound inv fund UpperB81V89T2.p32_6)) (join (r:=16) (h:=5) (NativeUpperPathAPI.sound inv fund UpperB81V89T2.p16_6) (NativeUpperPathAPI.sound inv fund UpperB81V89T3.p48_6))) (join (r:=8) (h:=4) (NativeUpperPathAPI.sound inv fund UpperB81V89T1.p8_5) (NativeUpperPathAPI.sound inv fund UpperB81V89T1.p24_5))) (join (r:=4) (h:=3) (NativeUpperPathAPI.sound inv fund UpperB81V89T0.p4_4) (join (r:=12) (h:=4) (join (r:=12) (h:=5) (join (r:=12) (h:=6) (NativeUpperPathAPI.sound inv fund UpperB81V89T3.p12_7) (join (r:=76) (h:=7) (join (r:=76) (h:=8) (join (r:=76) (h:=9) (join (r:=76) (h:=10) (join (r:=76) (h:=11) (NativeUpperPathAPI.sound inv fund UpperB81V89T5.p76_12) (join (r:=2124) (h:=12) (join (r:=2124) (h:=13) (join (r:=2124) (h:=14) (join (r:=2124) (h:=15) (NativeUpperPathAPI.sound inv fund UpperB81V89T9.p2124_16) (NativeUpperPathAPI.sound inv fund UpperB81V89T10.p34892_16)) (NativeUpperPathAPI.sound inv fund UpperB81V89T9.p18508_15)) (NativeUpperPathAPI.sound inv fund UpperB81V89T8.p10316_14)) (join (r:=6220) (h:=13) (join (r:=6220) (h:=14) (join (r:=6220) (h:=15) (NativeUpperPathAPI.sound inv fund UpperB81V89T10.p6220_16) (join (r:=38988) (h:=16) (NativeUpperPathAPI.sound inv fund UpperB81V89T11.p38988_17) (NativeUpperPathAPI.sound inv fund UpperB81V89T11.p104524_17))) (NativeUpperPathAPI.sound inv fund UpperB81V89T9.p22604_15)) (NativeUpperPathAPI.sound inv fund UpperB81V89T8.p14412_14)))) (join (r:=1100) (h:=11) (NativeUpperPathAPI.sound inv fund UpperB81V89T6.p1100_12) (join (r:=3148) (h:=12) (NativeUpperPathAPI.sound inv fund UpperB81V89T7.p3148_13) (join (r:=7244) (h:=13) (NativeUpperPathAPI.sound inv fund UpperB81V89T7.p7244_14) (join (r:=15436) (h:=14) (join (r:=15436) (h:=15) (join (r:=15436) (h:=16) (join (r:=15436) (h:=17) (NativeUpperPathAPI.sound inv fund UpperB81V89T11.p15436_18) (join (r:=146508) (h:=18) (NativeUpperPathAPI.sound inv fund UpperB81V89T12.p146508_19) (NativeUpperPathAPI.sound inv fund UpperB81V89T12.p408652_19))) (NativeUpperPathAPI.sound inv fund UpperB81V89T11.p80972_17)) (NativeUpperPathAPI.sound inv fund UpperB81V89T10.p48204_16)) (join (r:=31820) (h:=15) (join (r:=31820) (h:=16) (join (r:=31820) (h:=17) (NativeUpperPathAPI.sound inv fund UpperB81V89T12.p31820_18) (join (r:=162892) (h:=18) (NativeUpperPathAPI.sound inv fund UpperB81V89T12.p162892_19) (join (r:=425036) (h:=19) (join (r:=425036) (h:=20) (NativeUpperPathAPI.sound inv fund UpperB81V89T12.p425036_21) (join (r:=1473612) (h:=21) (join (r:=1473612) (h:=22) (NativeUpperPathAPI.sound inv fund UpperB81V89T13.p1473612_23) (NativeUpperPathAPI.sound inv fund UpperB81V89T13.p5667916_23)) (NativeUpperPathAPI.sound inv fund UpperB81V89T13.p3570764_22))) (NativeUpperPathAPI.sound inv fund UpperB81V89T12.p949324_20)))) (NativeUpperPathAPI.sound inv fund UpperB81V89T11.p97356_17)) (NativeUpperPathAPI.sound inv fund UpperB81V89T10.p64588_16))))))) (NativeUpperPathAPI.sound inv fund UpperB81V89T5.p588_10)) (NativeUpperPathAPI.sound inv fund UpperB81V89T4.p332_9)) (NativeUpperPathAPI.sound inv fund UpperB81V89T4.p204_8))) (NativeUpperPathAPI.sound inv fund UpperB81V89T3.p44_6)) (NativeUpperPathAPI.sound inv fund UpperB81V89T1.p28_5)))) (NativeUpperPathAPI.sound inv fund UpperB81V89T0.p2_2)) (NativeUpperPathAPI.sound inv fund UpperB81V89T0.p1_1))

theorem supported (w : ℕ) :
    NativeProfileFlow.Supported (3262650918149458+4874877920083968*(89+256*w)) := by
  have h := NativeProfileFlow.assemble (fs := forms) (b := buyer) (by decide +kernel) eligible
    (fun inv fund => graph inv fund) w
  have e : value buyer w = 3262650918149458+4874877920083968*(89+256*w) := by
    simp only [value,buyer,UpperB81V89Pool.A,UpperB81V89Pool.S]; ring
  rwa [e] at h
#print axioms supported
end CollatzConjecture.UpperB81V89
