import Collatz.Community.Ledger.S3AnchorCertificate

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3Hensel116115198

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorAssembly S3AnchorBlocks S3AnchorEvaluator

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

/- Candidate generation by upper-half Hensel correction.
The accepted anchorCheck independently verifies the final inverse. -/
def lift (W m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       lift W m f d (Nat.add c (Nat.shiftLeft upper b)))
def seed (W a : Nat) : Nat := lift W (powLo W 64 3 a 1) 64 1 1

theorem c0 : anchorCheck 117195198 117218080 48 80 8 5783010 1800001 114315198 1 (seed 5783010 114315198)=true := by decide +kernel

theorem r0 : RangeCond 116115198 119018080 114315198 116115199 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=114315198) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=5783010) c0 (by decide) (by decide) (by decide) (by decide)

theorem c1 : anchorCheck 117195198 117218080 48 80 8 9383012 1800001 112515197 1 (seed 9383012 112515197)=true := by decide +kernel

theorem r1 : RangeCond 116115198 119018080 112515197 114315198 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=112515197) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=9383012) c1 (by decide) (by decide) (by decide) (by decide)

theorem c2 : anchorCheck 117195198 117218080 48 80 8 12983014 1800001 110715196 1 (seed 12983014 110715196)=true := by decide +kernel

theorem r2 : RangeCond 116115198 119018080 110715196 112515197 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=110715196) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=12983014) c2 (by decide) (by decide) (by decide) (by decide)

theorem c3 : anchorCheck 117195198 117218080 48 80 8 16583016 1800001 108915195 1 (seed 16583016 108915195)=true := by decide +kernel

theorem r3 : RangeCond 116115198 119018080 108915195 110715196 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=108915195) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=16583016) c3 (by decide) (by decide) (by decide) (by decide)

theorem c4 : anchorCheck 117195198 117218080 48 80 8 20183018 1800001 107115194 1 (seed 20183018 107115194)=true := by decide +kernel

theorem r4 : RangeCond 116115198 119018080 107115194 108915195 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=107115194) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=20183018) c4 (by decide) (by decide) (by decide) (by decide)

theorem c5 : anchorCheck 117195198 117218080 48 80 8 23783020 1800001 105315193 1 (seed 23783020 105315193)=true := by decide +kernel

theorem r5 : RangeCond 116115198 119018080 105315193 107115194 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=105315193) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=23783020) c5 (by decide) (by decide) (by decide) (by decide)

theorem c6 : anchorCheck 117195198 117218080 48 80 8 27383022 1800001 103515192 1 (seed 27383022 103515192)=true := by decide +kernel

theorem r6 : RangeCond 116115198 119018080 103515192 105315193 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=103515192) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=27383022) c6 (by decide) (by decide) (by decide) (by decide)

theorem c7 : anchorCheck 117195198 117218080 48 80 8 30983024 1800001 101715191 1 (seed 30983024 101715191)=true := by decide +kernel

theorem r7 : RangeCond 116115198 119018080 101715191 103515192 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=101715191) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=30983024) c7 (by decide) (by decide) (by decide) (by decide)

theorem c8 : anchorCheck 117195198 117218080 48 80 8 34583026 1800001 99915190 1 (seed 34583026 99915190)=true := by decide +kernel

theorem r8 : RangeCond 116115198 119018080 99915190 101715191 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=99915190) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=34583026) c8 (by decide) (by decide) (by decide) (by decide)

theorem c9 : anchorCheck 117195198 117218080 48 80 8 38183028 1800001 98115189 1 (seed 38183028 98115189)=true := by decide +kernel

theorem r9 : RangeCond 116115198 119018080 98115189 99915190 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=98115189) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=38183028) c9 (by decide) (by decide) (by decide) (by decide)

theorem c10 : anchorCheck 117195198 117218080 48 80 8 41783030 1800001 96315188 1 (seed 41783030 96315188)=true := by decide +kernel

theorem r10 : RangeCond 116115198 119018080 96315188 98115189 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=96315188) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=41783030) c10 (by decide) (by decide) (by decide) (by decide)

theorem c11 : anchorCheck 117195198 117218080 48 80 8 45383032 1800001 94515187 1 (seed 45383032 94515187)=true := by decide +kernel

theorem r11 : RangeCond 116115198 119018080 94515187 96315188 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=94515187) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=45383032) c11 (by decide) (by decide) (by decide) (by decide)

theorem c12 : anchorCheck 117195198 117218080 48 80 8 48983034 1800001 92715186 1 (seed 48983034 92715186)=true := by decide +kernel

theorem r12 : RangeCond 116115198 119018080 92715186 94515187 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=92715186) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=48983034) c12 (by decide) (by decide) (by decide) (by decide)

theorem c13 : anchorCheck 117195198 117218080 48 80 8 52583036 1800001 90915185 1 (seed 52583036 90915185)=true := by decide +kernel

theorem r13 : RangeCond 116115198 119018080 90915185 92715186 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=90915185) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=52583036) c13 (by decide) (by decide) (by decide) (by decide)

theorem c14 : anchorCheck 117195198 117218080 48 80 8 56183038 1800001 89115184 1 (seed 56183038 89115184)=true := by decide +kernel

theorem r14 : RangeCond 116115198 119018080 89115184 90915185 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=89115184) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=56183038) c14 (by decide) (by decide) (by decide) (by decide)

theorem c15 : anchorCheck 117195198 117218080 48 80 8 59783040 1800001 87315183 1 (seed 59783040 87315183)=true := by decide +kernel

theorem r15 : RangeCond 116115198 119018080 87315183 89115184 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=87315183) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=59783040) c15 (by decide) (by decide) (by decide) (by decide)

theorem c16 : anchorCheck 117195198 117218080 48 80 8 63383042 1800001 85515182 1 (seed 63383042 85515182)=true := by decide +kernel

theorem r16 : RangeCond 116115198 119018080 85515182 87315183 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=85515182) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=63383042) c16 (by decide) (by decide) (by decide) (by decide)

theorem c17 : anchorCheck 117195198 117218080 48 80 8 66983044 1800001 83715181 1 (seed 66983044 83715181)=true := by decide +kernel

theorem r17 : RangeCond 116115198 119018080 83715181 85515182 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=83715181) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=66983044) c17 (by decide) (by decide) (by decide) (by decide)

theorem c18 : anchorCheck 117195198 117218080 48 80 8 70583046 1800001 81915180 1 (seed 70583046 81915180)=true := by decide +kernel

theorem r18 : RangeCond 116115198 119018080 81915180 83715181 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=81915180) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=70583046) c18 (by decide) (by decide) (by decide) (by decide)

theorem c19 : anchorCheck 117195198 117218080 48 80 8 74183048 1800001 80115179 1 (seed 74183048 80115179)=true := by decide +kernel

theorem r19 : RangeCond 116115198 119018080 80115179 81915180 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=80115179) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=74183048) c19 (by decide) (by decide) (by decide) (by decide)

theorem c20 : anchorCheck 117195198 117218080 48 80 8 77783050 1800001 78315178 1 (seed 77783050 78315178)=true := by decide +kernel

theorem r20 : RangeCond 116115198 119018080 78315178 80115179 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=78315178) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=77783050) c20 (by decide) (by decide) (by decide) (by decide)

theorem c21 : anchorCheck 117195198 117218080 48 80 8 81383052 1800001 76515177 1 (seed 81383052 76515177)=true := by decide +kernel

theorem r21 : RangeCond 116115198 119018080 76515177 78315178 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=76515177) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=81383052) c21 (by decide) (by decide) (by decide) (by decide)

theorem c22 : anchorCheck 117195198 117218080 48 80 8 84983054 1800001 74715176 1 (seed 84983054 74715176)=true := by decide +kernel

theorem r22 : RangeCond 116115198 119018080 74715176 76515177 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=74715176) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=84983054) c22 (by decide) (by decide) (by decide) (by decide)

theorem c23 : anchorCheck 117195198 117218080 48 80 8 88583056 1800001 72915175 1 (seed 88583056 72915175)=true := by decide +kernel

theorem r23 : RangeCond 116115198 119018080 72915175 74715176 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=72915175) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=88583056) c23 (by decide) (by decide) (by decide) (by decide)

theorem c24 : anchorCheck 117195198 117218080 48 80 8 92183058 1800001 71115174 1 (seed 92183058 71115174)=true := by decide +kernel

theorem r24 : RangeCond 116115198 119018080 71115174 72915175 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=71115174) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=92183058) c24 (by decide) (by decide) (by decide) (by decide)

theorem c25 : anchorCheck 117195198 117218080 48 80 8 95783060 1800001 69315173 1 (seed 95783060 69315173)=true := by decide +kernel

theorem r25 : RangeCond 116115198 119018080 69315173 71115174 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=69315173) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=95783060) c25 (by decide) (by decide) (by decide) (by decide)

theorem c26 : anchorCheck 117195198 117218080 48 80 8 99383062 1800001 67515172 1 (seed 99383062 67515172)=true := by decide +kernel

theorem r26 : RangeCond 116115198 119018080 67515172 69315173 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=67515172) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=99383062) c26 (by decide) (by decide) (by decide) (by decide)

theorem c27 : anchorCheck 117195198 117218080 48 80 8 102983064 1800001 65715171 1 (seed 102983064 65715171)=true := by decide +kernel

theorem r27 : RangeCond 116115198 119018080 65715171 67515172 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=65715171) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=102983064) c27 (by decide) (by decide) (by decide) (by decide)

theorem c28 : anchorCheck 117195198 117218080 48 80 8 106583066 1800001 63915170 1 (seed 106583066 63915170)=true := by decide +kernel

theorem r28 : RangeCond 116115198 119018080 63915170 65715171 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=63915170) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=106583066) c28 (by decide) (by decide) (by decide) (by decide)

theorem c29 : anchorCheck 117195198 117218080 48 80 8 110183068 1800001 62115169 1 (seed 110183068 62115169)=true := by decide +kernel

theorem r29 : RangeCond 116115198 119018080 62115169 63915170 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=62115169) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=110183068) c29 (by decide) (by decide) (by decide) (by decide)

theorem c30 : anchorCheck 117195198 117218080 48 80 8 113783070 1800001 60315168 1 (seed 113783070 60315168)=true := by decide +kernel

theorem r30 : RangeCond 116115198 119018080 60315168 62115169 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=60315168) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=113783070) c30 (by decide) (by decide) (by decide) (by decide)

theorem c31 : anchorCheck 117195198 117218080 48 80 8 117383072 1800001 58515167 1 (seed 117383072 58515167)=true := by decide +kernel

theorem r31 : RangeCond 116115198 119018080 58515167 60315168 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=58515167) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=117383072) c31 (by decide) (by decide) (by decide) (by decide)

theorem c32 : anchorCheck 117195198 117218080 48 80 8 120983074 1800001 56715166 1 (seed 120983074 56715166)=true := by decide +kernel

theorem r32 : RangeCond 116115198 119018080 56715166 58515167 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=56715166) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=120983074) c32 (by decide) (by decide) (by decide) (by decide)

theorem c33 : anchorCheck 117195198 117218080 48 80 8 124583076 1800001 54915165 1 (seed 124583076 54915165)=true := by decide +kernel

theorem r33 : RangeCond 116115198 119018080 54915165 56715166 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=54915165) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=124583076) c33 (by decide) (by decide) (by decide) (by decide)

theorem c34 : anchorCheck 117195198 117218080 48 80 8 128183078 1800001 53115164 1 (seed 128183078 53115164)=true := by decide +kernel

theorem r34 : RangeCond 116115198 119018080 53115164 54915165 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=53115164) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=128183078) c34 (by decide) (by decide) (by decide) (by decide)

theorem c35 : anchorCheck 117195198 117218080 48 80 8 131783080 1800001 51315163 1 (seed 131783080 51315163)=true := by decide +kernel

theorem r35 : RangeCond 116115198 119018080 51315163 53115164 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=51315163) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=131783080) c35 (by decide) (by decide) (by decide) (by decide)

theorem c36 : anchorCheck 117195198 117218080 48 80 8 135383082 1800001 49515162 1 (seed 135383082 49515162)=true := by decide +kernel

theorem r36 : RangeCond 116115198 119018080 49515162 51315163 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=49515162) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=135383082) c36 (by decide) (by decide) (by decide) (by decide)

theorem c37 : anchorCheck 117195198 117218080 48 80 8 138983084 1800001 47715161 1 (seed 138983084 47715161)=true := by decide +kernel

theorem r37 : RangeCond 116115198 119018080 47715161 49515162 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=47715161) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=138983084) c37 (by decide) (by decide) (by decide) (by decide)

theorem c38 : anchorCheck 117195198 117218080 48 80 8 142583086 1800001 45915160 1 (seed 142583086 45915160)=true := by decide +kernel

theorem r38 : RangeCond 116115198 119018080 45915160 47715161 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=45915160) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=142583086) c38 (by decide) (by decide) (by decide) (by decide)

theorem c39 : anchorCheck 117195198 117218080 48 80 8 146183088 1800001 44115159 1 (seed 146183088 44115159)=true := by decide +kernel

theorem r39 : RangeCond 116115198 119018080 44115159 45915160 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=44115159) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=146183088) c39 (by decide) (by decide) (by decide) (by decide)

theorem c40 : anchorCheck 117195198 117218080 48 80 8 149783090 1800001 42315158 1 (seed 149783090 42315158)=true := by decide +kernel

theorem r40 : RangeCond 116115198 119018080 42315158 44115159 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=42315158) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=149783090) c40 (by decide) (by decide) (by decide) (by decide)

theorem c41 : anchorCheck 117195198 117218080 48 80 8 153383092 1800001 40515157 1 (seed 153383092 40515157)=true := by decide +kernel

theorem r41 : RangeCond 116115198 119018080 40515157 42315158 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=40515157) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=153383092) c41 (by decide) (by decide) (by decide) (by decide)

theorem c42 : anchorCheck 117195198 117218080 48 80 8 156983094 1800001 38715156 1 (seed 156983094 38715156)=true := by decide +kernel

theorem r42 : RangeCond 116115198 119018080 38715156 40515157 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=38715156) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=156983094) c42 (by decide) (by decide) (by decide) (by decide)

theorem c43 : anchorCheck 117195198 117218080 48 80 8 160583096 1800001 36915155 1 (seed 160583096 36915155)=true := by decide +kernel

theorem r43 : RangeCond 116115198 119018080 36915155 38715156 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=36915155) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=160583096) c43 (by decide) (by decide) (by decide) (by decide)

theorem c44 : anchorCheck 117195198 117218080 48 80 8 164183098 1800001 35115154 1 (seed 164183098 35115154)=true := by decide +kernel

theorem r44 : RangeCond 116115198 119018080 35115154 36915155 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=35115154) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=164183098) c44 (by decide) (by decide) (by decide) (by decide)

theorem c45 : anchorCheck 117195198 117218080 48 80 8 167783100 1800001 33315153 1 (seed 167783100 33315153)=true := by decide +kernel

theorem r45 : RangeCond 116115198 119018080 33315153 35115154 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=33315153) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=167783100) c45 (by decide) (by decide) (by decide) (by decide)

theorem c46 : anchorCheck 117195198 117218080 48 80 8 171383102 1800001 31515152 1 (seed 171383102 31515152)=true := by decide +kernel

theorem r46 : RangeCond 116115198 119018080 31515152 33315153 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=31515152) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=171383102) c46 (by decide) (by decide) (by decide) (by decide)

theorem c47 : anchorCheck 117195198 117218080 48 80 8 174983104 1800001 29715151 1 (seed 174983104 29715151)=true := by decide +kernel

theorem r47 : RangeCond 116115198 119018080 29715151 31515152 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=29715151) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=174983104) c47 (by decide) (by decide) (by decide) (by decide)

theorem c48 : anchorCheck 117195198 117218080 48 80 8 178583106 1800001 27915150 1 (seed 178583106 27915150)=true := by decide +kernel

theorem r48 : RangeCond 116115198 119018080 27915150 29715151 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=27915150) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=178583106) c48 (by decide) (by decide) (by decide) (by decide)

theorem c49 : anchorCheck 117195198 117218080 48 80 8 182183108 1800001 26115149 1 (seed 182183108 26115149)=true := by decide +kernel

theorem r49 : RangeCond 116115198 119018080 26115149 27915150 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=26115149) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=182183108) c49 (by decide) (by decide) (by decide) (by decide)

theorem c50 : anchorCheck 117195198 117218080 48 80 8 185783110 1800001 24315148 1 (seed 185783110 24315148)=true := by decide +kernel

theorem r50 : RangeCond 116115198 119018080 24315148 26115149 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=24315148) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=185783110) c50 (by decide) (by decide) (by decide) (by decide)

theorem c51 : anchorCheck 117195198 117218080 48 80 8 189383112 1800001 22515147 1 (seed 189383112 22515147)=true := by decide +kernel

theorem r51 : RangeCond 116115198 119018080 22515147 24315148 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=22515147) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=189383112) c51 (by decide) (by decide) (by decide) (by decide)

theorem c52 : anchorCheck 117195198 117218080 48 80 8 192983114 1800001 20715146 1 (seed 192983114 20715146)=true := by decide +kernel

theorem r52 : RangeCond 116115198 119018080 20715146 22515147 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=20715146) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=192983114) c52 (by decide) (by decide) (by decide) (by decide)

theorem c53 : anchorCheck 117195198 117218080 48 80 8 196583116 1800001 18915145 1 (seed 196583116 18915145)=true := by decide +kernel

theorem r53 : RangeCond 116115198 119018080 18915145 20715146 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=18915145) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=196583116) c53 (by decide) (by decide) (by decide) (by decide)

theorem c54 : anchorCheck 117195198 117218080 48 80 8 200183118 1800001 17115144 1 (seed 200183118 17115144)=true := by decide +kernel

theorem r54 : RangeCond 116115198 119018080 17115144 18915145 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=17115144) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=200183118) c54 (by decide) (by decide) (by decide) (by decide)

theorem c55 : anchorCheck 117195198 117218080 48 80 8 203783120 1800001 15315143 1 (seed 203783120 15315143)=true := by decide +kernel

theorem r55 : RangeCond 116115198 119018080 15315143 17115144 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=15315143) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=203783120) c55 (by decide) (by decide) (by decide) (by decide)

theorem c56 : anchorCheck 117195198 117218080 48 80 8 207383122 1800001 13515142 1 (seed 207383122 13515142)=true := by decide +kernel

theorem r56 : RangeCond 116115198 119018080 13515142 15315143 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=13515142) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=207383122) c56 (by decide) (by decide) (by decide) (by decide)

theorem c57 : anchorCheck 117195198 117218080 48 80 8 210983124 1800001 11715141 1 (seed 210983124 11715141)=true := by decide +kernel

theorem r57 : RangeCond 116115198 119018080 11715141 13515142 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=11715141) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=210983124) c57 (by decide) (by decide) (by decide) (by decide)

theorem c58 : anchorCheck 117195198 117218080 48 80 8 214583126 1800001 9915140 1 (seed 214583126 9915140)=true := by decide +kernel

theorem r58 : RangeCond 116115198 119018080 9915140 11715141 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=9915140) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=214583126) c58 (by decide) (by decide) (by decide) (by decide)

theorem c59 : anchorCheck 117195198 117218080 48 80 8 218183128 1800001 8115139 1 (seed 218183128 8115139)=true := by decide +kernel

theorem r59 : RangeCond 116115198 119018080 8115139 9915140 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=8115139) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=218183128) c59 (by decide) (by decide) (by decide) (by decide)

theorem c60 : anchorCheck 117195198 117218080 48 80 8 221783130 1800001 6315138 1 (seed 221783130 6315138)=true := by decide +kernel

theorem r60 : RangeCond 116115198 119018080 6315138 8115139 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=6315138) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=221783130) c60 (by decide) (by decide) (by decide) (by decide)

theorem c61 : anchorCheck 117195198 117218080 48 80 8 225383132 1800001 4515137 1 (seed 225383132 4515137)=true := by decide +kernel

theorem r61 : RangeCond 116115198 119018080 4515137 6315138 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=4515137) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=225383132) c61 (by decide) (by decide) (by decide) (by decide)

theorem c62 : anchorCheck 117195198 117218080 48 80 8 228983134 1800001 2715136 1 (seed 228983134 2715136)=true := by decide +kernel

theorem r62 : RangeCond 116115198 119018080 2715136 4515137 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=2715136) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=228983134) c62 (by decide) (by decide) (by decide) (by decide)

theorem c63 : anchorCheck 117195198 117218080 48 80 8 232583136 1800001 915135 1 (seed 232583136 915135)=true := by decide +kernel

theorem r63 : RangeCond 116115198 119018080 915135 2715136 := by

  exact checked_range (N:=116115198) (B:=119018080) (top:=915135) (h:=1800000) (σ:=1080000) (cnt:=1) (W:=232583136) c63 (by decide) (by decide) (by decide) (by decide)

theorem suffix : RangeCond 116115198 119018080 915135 116115199 := (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans r63 r62) r61) r60) r59) r58) r57) r56) r55) r54) r53) r52) r51) r50) r49) r48) r47) r46) r45) r44) r43) r42) r41) r40) r39) r38) r37) r36) r35) r34) r33) r32) r31) r30) r29) r28) r27) r26) r25) r24) r23) r22) r21) r20) r19) r18) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1) r0)

theorem allPairs : AllPairs 116115198 119018080 := by

  apply allPairs_of_suffix (N:=116115198) (K:=2902882) (M:=1814301) (σ:=1088581) (by decide) (by decide)

  intro a ha hb haN

  exact suffix a (by omega) hb haN

open ThreeRiseArithmetic

theorem actual {a b e f x y z : ℕ} (r1 : Run a e x y) (r2 : Run b f y z)

    (hx : x+1≤2^116115198) : a+b≤119018080 := S3AnchorActualClient.universal allPairs r1 r2 hx

end CollatzConjecture.S3Hensel116115198

#print axioms CollatzConjecture.S3Hensel116115198.allPairs

#print axioms CollatzConjecture.S3Hensel116115198.actual
