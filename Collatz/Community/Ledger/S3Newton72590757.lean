import Collatz.Community.Ledger.S3AnchorCertificate

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3Newton72590757

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorAssembly S3AnchorBlocks S3AnchorEvaluator

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

/- Candidate generation by precision doubling only. anchorCheck
independently verifies the final inverse, so no correctness premise about
this generator occurs in any final row statement. -/
def newton (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let v:=lo (Nat.mul (lo m d) c) d
       let next:=lo (Nat.mul c (Nat.sub (Nat.add (p2 d) 2) v)) d
       newton W m f d next)
def seed (W a : Nat) : Nat := newton W (powLo W 64 3 a 1) 64 1 1

theorem c0 : anchorCheck 73250757 73305526 48 80 8 5774900 1100001 71490757 2 (seed 5774900 71490757)=true := by decide +kernel

theorem r0 : RangeCond 72590757 74405526 70390756 72590758 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=71490757) (h:=1100000) (σ:=660000) (cnt:=2) (W:=5774900) c0 (by decide) (by decide) (by decide) (by decide)

theorem c1 : anchorCheck 73250757 73305526 48 80 8 10174904 1100001 69290755 2 (seed 10174904 69290755)=true := by decide +kernel

theorem r1 : RangeCond 72590757 74405526 68190754 70390756 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=69290755) (h:=1100000) (σ:=660000) (cnt:=2) (W:=10174904) c1 (by decide) (by decide) (by decide) (by decide)

theorem c2 : anchorCheck 73250757 73305526 48 80 8 14574908 1100001 67090753 2 (seed 14574908 67090753)=true := by decide +kernel

theorem r2 : RangeCond 72590757 74405526 65990752 68190754 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=67090753) (h:=1100000) (σ:=660000) (cnt:=2) (W:=14574908) c2 (by decide) (by decide) (by decide) (by decide)

theorem c3 : anchorCheck 73250757 73305526 48 80 8 18974912 1100001 64890751 2 (seed 18974912 64890751)=true := by decide +kernel

theorem r3 : RangeCond 72590757 74405526 63790750 65990752 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=64890751) (h:=1100000) (σ:=660000) (cnt:=2) (W:=18974912) c3 (by decide) (by decide) (by decide) (by decide)

theorem c4 : anchorCheck 73250757 73305526 48 80 8 23374916 1100001 62690749 2 (seed 23374916 62690749)=true := by decide +kernel

theorem r4 : RangeCond 72590757 74405526 61590748 63790750 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=62690749) (h:=1100000) (σ:=660000) (cnt:=2) (W:=23374916) c4 (by decide) (by decide) (by decide) (by decide)

theorem c5 : anchorCheck 73250757 73305526 48 80 8 27774920 1100001 60490747 2 (seed 27774920 60490747)=true := by decide +kernel

theorem r5 : RangeCond 72590757 74405526 59390746 61590748 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=60490747) (h:=1100000) (σ:=660000) (cnt:=2) (W:=27774920) c5 (by decide) (by decide) (by decide) (by decide)

theorem c6 : anchorCheck 73250757 73305526 48 80 8 32174924 1100001 58290745 2 (seed 32174924 58290745)=true := by decide +kernel

theorem r6 : RangeCond 72590757 74405526 57190744 59390746 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=58290745) (h:=1100000) (σ:=660000) (cnt:=2) (W:=32174924) c6 (by decide) (by decide) (by decide) (by decide)

theorem c7 : anchorCheck 73250757 73305526 48 80 8 36574928 1100001 56090743 2 (seed 36574928 56090743)=true := by decide +kernel

theorem r7 : RangeCond 72590757 74405526 54990742 57190744 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=56090743) (h:=1100000) (σ:=660000) (cnt:=2) (W:=36574928) c7 (by decide) (by decide) (by decide) (by decide)

theorem c8 : anchorCheck 73250757 73305526 48 80 8 40974932 1100001 53890741 2 (seed 40974932 53890741)=true := by decide +kernel

theorem r8 : RangeCond 72590757 74405526 52790740 54990742 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=53890741) (h:=1100000) (σ:=660000) (cnt:=2) (W:=40974932) c8 (by decide) (by decide) (by decide) (by decide)

theorem c9 : anchorCheck 73250757 73305526 48 80 8 45374936 1100001 51690739 2 (seed 45374936 51690739)=true := by decide +kernel

theorem r9 : RangeCond 72590757 74405526 50590738 52790740 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=51690739) (h:=1100000) (σ:=660000) (cnt:=2) (W:=45374936) c9 (by decide) (by decide) (by decide) (by decide)

theorem c10 : anchorCheck 73250757 73305526 48 80 8 49774940 1100001 49490737 2 (seed 49774940 49490737)=true := by decide +kernel

theorem r10 : RangeCond 72590757 74405526 48390736 50590738 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=49490737) (h:=1100000) (σ:=660000) (cnt:=2) (W:=49774940) c10 (by decide) (by decide) (by decide) (by decide)

theorem c11 : anchorCheck 73250757 73305526 48 80 8 54174944 1100001 47290735 2 (seed 54174944 47290735)=true := by decide +kernel

theorem r11 : RangeCond 72590757 74405526 46190734 48390736 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=47290735) (h:=1100000) (σ:=660000) (cnt:=2) (W:=54174944) c11 (by decide) (by decide) (by decide) (by decide)

theorem c12 : anchorCheck 73250757 73305526 48 80 8 58574948 1100001 45090733 2 (seed 58574948 45090733)=true := by decide +kernel

theorem r12 : RangeCond 72590757 74405526 43990732 46190734 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=45090733) (h:=1100000) (σ:=660000) (cnt:=2) (W:=58574948) c12 (by decide) (by decide) (by decide) (by decide)

theorem c13 : anchorCheck 73250757 73305526 48 80 8 62974952 1100001 42890731 2 (seed 62974952 42890731)=true := by decide +kernel

theorem r13 : RangeCond 72590757 74405526 41790730 43990732 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=42890731) (h:=1100000) (σ:=660000) (cnt:=2) (W:=62974952) c13 (by decide) (by decide) (by decide) (by decide)

theorem c14 : anchorCheck 73250757 73305526 48 80 8 67374956 1100001 40690729 2 (seed 67374956 40690729)=true := by decide +kernel

theorem r14 : RangeCond 72590757 74405526 39590728 41790730 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=40690729) (h:=1100000) (σ:=660000) (cnt:=2) (W:=67374956) c14 (by decide) (by decide) (by decide) (by decide)

theorem c15 : anchorCheck 73250757 73305526 48 80 8 71774960 1100001 38490727 2 (seed 71774960 38490727)=true := by decide +kernel

theorem r15 : RangeCond 72590757 74405526 37390726 39590728 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=38490727) (h:=1100000) (σ:=660000) (cnt:=2) (W:=71774960) c15 (by decide) (by decide) (by decide) (by decide)

theorem c16 : anchorCheck 73250757 73305526 48 80 8 76174964 1100001 36290725 2 (seed 76174964 36290725)=true := by decide +kernel

theorem r16 : RangeCond 72590757 74405526 35190724 37390726 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=36290725) (h:=1100000) (σ:=660000) (cnt:=2) (W:=76174964) c16 (by decide) (by decide) (by decide) (by decide)

theorem c17 : anchorCheck 73250757 73305526 48 80 8 80574968 1100001 34090723 2 (seed 80574968 34090723)=true := by decide +kernel

theorem r17 : RangeCond 72590757 74405526 32990722 35190724 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=34090723) (h:=1100000) (σ:=660000) (cnt:=2) (W:=80574968) c17 (by decide) (by decide) (by decide) (by decide)

theorem c18 : anchorCheck 73250757 73305526 48 80 8 84974972 1100001 31890721 2 (seed 84974972 31890721)=true := by decide +kernel

theorem r18 : RangeCond 72590757 74405526 30790720 32990722 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=31890721) (h:=1100000) (σ:=660000) (cnt:=2) (W:=84974972) c18 (by decide) (by decide) (by decide) (by decide)

theorem c19 : anchorCheck 73250757 73305526 48 80 8 89374976 1100001 29690719 2 (seed 89374976 29690719)=true := by decide +kernel

theorem r19 : RangeCond 72590757 74405526 28590718 30790720 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=29690719) (h:=1100000) (σ:=660000) (cnt:=2) (W:=89374976) c19 (by decide) (by decide) (by decide) (by decide)

theorem c20 : anchorCheck 73250757 73305526 48 80 8 93774980 1100001 27490717 2 (seed 93774980 27490717)=true := by decide +kernel

theorem r20 : RangeCond 72590757 74405526 26390716 28590718 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=27490717) (h:=1100000) (σ:=660000) (cnt:=2) (W:=93774980) c20 (by decide) (by decide) (by decide) (by decide)

theorem c21 : anchorCheck 73250757 73305526 48 80 8 98174984 1100001 25290715 2 (seed 98174984 25290715)=true := by decide +kernel

theorem r21 : RangeCond 72590757 74405526 24190714 26390716 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=25290715) (h:=1100000) (σ:=660000) (cnt:=2) (W:=98174984) c21 (by decide) (by decide) (by decide) (by decide)

theorem c22 : anchorCheck 73250757 73305526 48 80 8 102574988 1100001 23090713 2 (seed 102574988 23090713)=true := by decide +kernel

theorem r22 : RangeCond 72590757 74405526 21990712 24190714 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=23090713) (h:=1100000) (σ:=660000) (cnt:=2) (W:=102574988) c22 (by decide) (by decide) (by decide) (by decide)

theorem c23 : anchorCheck 73250757 73305526 48 80 8 106974992 1100001 20890711 2 (seed 106974992 20890711)=true := by decide +kernel

theorem r23 : RangeCond 72590757 74405526 19790710 21990712 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=20890711) (h:=1100000) (σ:=660000) (cnt:=2) (W:=106974992) c23 (by decide) (by decide) (by decide) (by decide)

theorem c24 : anchorCheck 73250757 73305526 48 80 8 111374996 1100001 18690709 2 (seed 111374996 18690709)=true := by decide +kernel

theorem r24 : RangeCond 72590757 74405526 17590708 19790710 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=18690709) (h:=1100000) (σ:=660000) (cnt:=2) (W:=111374996) c24 (by decide) (by decide) (by decide) (by decide)

theorem c25 : anchorCheck 73250757 73305526 48 80 8 115775000 1100001 16490707 2 (seed 115775000 16490707)=true := by decide +kernel

theorem r25 : RangeCond 72590757 74405526 15390706 17590708 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=16490707) (h:=1100000) (σ:=660000) (cnt:=2) (W:=115775000) c25 (by decide) (by decide) (by decide) (by decide)

theorem c26 : anchorCheck 73250757 73305526 48 80 8 120175004 1100001 14290705 2 (seed 120175004 14290705)=true := by decide +kernel

theorem r26 : RangeCond 72590757 74405526 13190704 15390706 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=14290705) (h:=1100000) (σ:=660000) (cnt:=2) (W:=120175004) c26 (by decide) (by decide) (by decide) (by decide)

theorem c27 : anchorCheck 73250757 73305526 48 80 8 124575008 1100001 12090703 2 (seed 124575008 12090703)=true := by decide +kernel

theorem r27 : RangeCond 72590757 74405526 10990702 13190704 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=12090703) (h:=1100000) (σ:=660000) (cnt:=2) (W:=124575008) c27 (by decide) (by decide) (by decide) (by decide)

theorem c28 : anchorCheck 73250757 73305526 48 80 8 128975012 1100001 9890701 2 (seed 128975012 9890701)=true := by decide +kernel

theorem r28 : RangeCond 72590757 74405526 8790700 10990702 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=9890701) (h:=1100000) (σ:=660000) (cnt:=2) (W:=128975012) c28 (by decide) (by decide) (by decide) (by decide)

theorem c29 : anchorCheck 73250757 73305526 48 80 8 133375016 1100001 7690699 2 (seed 133375016 7690699)=true := by decide +kernel

theorem r29 : RangeCond 72590757 74405526 6590698 8790700 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=7690699) (h:=1100000) (σ:=660000) (cnt:=2) (W:=133375016) c29 (by decide) (by decide) (by decide) (by decide)

theorem c30 : anchorCheck 73250757 73305526 48 80 8 137775020 1100001 5490697 2 (seed 137775020 5490697)=true := by decide +kernel

theorem r30 : RangeCond 72590757 74405526 4390696 6590698 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=5490697) (h:=1100000) (σ:=660000) (cnt:=2) (W:=137775020) c30 (by decide) (by decide) (by decide) (by decide)

theorem c31 : anchorCheck 73250757 73305526 48 80 8 142175024 1100001 3290695 2 (seed 142175024 3290695)=true := by decide +kernel

theorem r31 : RangeCond 72590757 74405526 2190694 4390696 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=3290695) (h:=1100000) (σ:=660000) (cnt:=2) (W:=142175024) c31 (by decide) (by decide) (by decide) (by decide)

theorem c32 : anchorCheck 73250757 73305526 48 80 8 144375026 1100001 1090693 1 (seed 144375026 1090693)=true := by decide +kernel

theorem r32 : RangeCond 72590757 74405526 1090693 2190694 := by

  exact checked_range (N:=72590757) (B:=74405526) (top:=1090693) (h:=1100000) (σ:=660000) (cnt:=1) (W:=144375026) c32 (by decide) (by decide) (by decide) (by decide)

theorem suffix : RangeCond 72590757 74405526 1090693 72590758 := (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans r32 r31) r30) r29) r28) r27) r26) r25) r24) r23) r22) r21) r20) r19) r18) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1) r0)

theorem allPairs : AllPairs 72590757 74405526 := by

  apply allPairs_of_suffix (N:=72590757) (K:=1814769) (M:=1134230) (σ:=680538) (by decide) (by decide)

  intro a ha hb haN

  exact suffix a (by omega) hb haN

open ThreeRiseArithmetic

theorem actual {a b e f x y z : ℕ} (r1 : Run a e x y) (r2 : Run b f y z)

    (hx : x+1≤2^72590757) : a+b≤74405526 := S3AnchorActualClient.universal allPairs r1 r2 hx

end CollatzConjecture.S3Newton72590757

#print axioms CollatzConjecture.S3Newton72590757.allPairs

#print axioms CollatzConjecture.S3Newton72590757.actual
