import Mathlib
import Collatz.Community.Ledger.CdeaDeltaNegOneStage1

/-! [lean-c] Stage2 finite box for lean-2359edef65d1: k<=8,a<=7,e=2..8,
d<=8-e (196 tuples). Each tuple: one partner (ACDE/DEAC/EACD at some t)
whose gap over CDEA is affine in c and >=0 at c=8/9 and c=2, hence on
[8/9,2]. Abstract expressions only; beta identification NOT claimed. -/

namespace CollatzConjecture.CdeaDeltaNegOneBox
open CollatzConjecture.CdeaDeltaNegOneStage1

/-- EACD order value. -/
def eacd (X Y U V c : ℝ) : ℝ :=
  (1 - V) * 2 * X * Y * U + (1 - X) * (-2) * Y * U
    + (1 - Y) * c * U + (1 - U) * (-c)

/-- a=1 e=2 d=0 partner DEAC(t=2) gaps 77/72 at 8/9, 1 at 2. -/
theorem box_1_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/2 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=1 e=2 d=1 partner EACD(t=2) gaps 61/144 at 8/9, 1/4 at 2. -/
theorem box_1_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ eacd (1/2 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea eacd
  linarith

/-- a=1 e=2 d=2 partner ACDE(t=3) gaps 0 at 8/9, 25/8 at 2. -/
theorem box_1_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ acde (1 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=2 d=3 partner ACDE(t=2) gaps 1/64 at 8/9, 163/32 at 2. -/
theorem box_1_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=2 d=4 partner ACDE(t=2) gaps 83/128 at 8/9, 569/64 at 2. -/
theorem box_1_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=2 d=5 partner ACDE(t=2) gaps 409/256 at 8/9, 1867/128 at 2. -/
theorem box_1_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=2 d=6 partner ACDE(t=2) gaps 1547/512 at 8/9, 5921/256 at 2. -/
theorem box_1_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=3 d=0 partner DEAC(t=2) gaps 253/144 at 8/9, 17/16 at 2. -/
theorem box_1_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/4 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=1 e=3 d=1 partner EACD(t=2) gaps 379/576 at 8/9, 1/4 at 2. -/
theorem box_1_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ eacd (1/4 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea eacd
  linarith

/-- a=1 e=3 d=2 partner ACDE(t=3) gaps 145/128 at 8/9, 425/64 at 2. -/
theorem box_1_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=3 d=3 partner ACDE(t=3) gaps 803/256 at 8/9, 1579/128 at 2. -/
theorem box_1_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=3 d=4 partner ACDE(t=3) gaps 3145/512 at 8/9, 5345/256 at 2. -/
theorem box_1_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=3 d=5 partner ACDE(t=3) gaps 10907/1024 at 8/9, 17251/512 at 2. -/
theorem box_1_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/2 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=4 d=0 partner ACDE(t=2) gaps 117/128 at 8/9, 281/64 at 2. -/
theorem box_1_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=4 d=1 partner EACD(t=2) gaps 2569/2304 at 8/9, 17/32 at 2. -/
theorem box_1_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ eacd (1/8 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea eacd
  linarith

/-- a=1 e=4 d=2 partner ACDE(t=3) gaps 1801/512 at 8/9, 3293/256 at 2. -/
theorem box_1_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=4 d=3 partner ACDE(t=3) gaps 5627/1024 at 8/9, 10231/512 at 2. -/
theorem box_1_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=4 d=4 partner ACDE(t=3) gaps 17329/2048 at 8/9, 31397/1024 at 2. -/
theorem box_1_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=5 d=0 partner ACDE(t=2) gaps 1503/512 at 8/9, 2339/256 at 2. -/
theorem box_1_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=5 d=1 partner ACDE(t=2) gaps 1197/1024 at 8/9, 4921/512 at 2. -/
theorem box_1_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=5 d=2 partner ACDE(t=3) gaps 15583/2048 at 8/9, 23459/1024 at 2. -/
theorem box_1_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=5 d=3 partner ACDE(t=3) gaps 40157/4096 at 8/9, 66601/2048 at 2. -/
theorem box_1_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=6 d=0 partner ACDE(t=2) gaps 12573/2048 at 8/9, 16889/1024 at 2. -/
theorem box_1_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=6 d=1 partner ACDE(t=2) gaps 13239/4096 at 8/9, 34507/2048 at 2. -/
theorem box_1_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=6 d=2 partner ACDE(t=3) gaps 115765/8192 at 8/9, 157745/4096 at 2. -/
theorem box_1_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=7 d=0 partner ACDE(t=2) gaps 90711/8192 at 8/9, 113483/4096 at 2. -/
theorem box_1_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=7 d=1 partner ACDE(t=2) gaps 106821/16384 at 8/9, 229153/8192 at 2. -/
theorem box_1_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=1 e=8 d=0 partner ACDE(t=2) gaps 608517/32768 at 8/9, 731681/16384 at 2. -/
theorem box_1_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/2 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=2 d=0 partner DEAC(t=2) gaps 181/144 at 8/9, 3/2 at 2. -/
theorem box_2_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/4 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=2 e=2 d=1 partner DEAC(t=2) gaps 145/144 at 8/9, 15/16 at 2. -/
theorem box_2_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/4 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=2 e=2 d=2 partner DEAC(t=2) gaps 91/144 at 8/9, 3/32 at 2. -/
theorem box_2_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/4 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=2 e=2 d=3 partner ACDE(t=2) gaps 3/128 at 8/9, 489/64 at 2. -/
theorem box_2_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=2 d=4 partner ACDE(t=2) gaps 249/256 at 8/9, 1707/128 at 2. -/
theorem box_2_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=2 d=5 partner ACDE(t=2) gaps 1227/512 at 8/9, 5601/256 at 2. -/
theorem box_2_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=2 d=6 partner ACDE(t=2) gaps 4641/1024 at 8/9, 17763/512 at 2. -/
theorem box_2_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=3 d=0 partner DEAC(t=2) gaps 461/288 at 8/9, 49/32 at 2. -/
theorem box_2_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/8 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=2 e=3 d=1 partner DEAC(t=2) gaps 299/288 at 8/9, 17/64 at 2. -/
theorem box_2_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/8 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=2 e=3 d=2 partner EACD(t=2) gaps 1417/2304 at 8/9, 19/8 at 2. -/
theorem box_2_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ eacd (1/8 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea eacd
  linarith

/-- a=2 e=3 d=3 partner ACDE(t=3) gaps 2409/512 at 8/9, 4737/256 at 2. -/
theorem box_2_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/4 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=3 d=4 partner ACDE(t=2) gaps 127/1024 at 8/9, 9591/512 at 2. -/
theorem box_2_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=3 d=5 partner ACDE(t=2) gaps 1469/2048 at 8/9, 30117/1024 at 2. -/
theorem box_2_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=4 d=0 partner ACDE(t=2) gaps 13/256 at 8/9, 609/128 at 2. -/
theorem box_2_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=4 d=1 partner EACD(t=2) gaps 7721/4608 at 8/9, 233/64 at 2. -/
theorem box_2_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ eacd (1/16 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea eacd
  linarith

/-- a=2 e=4 d=2 partner EACD(t=2) gaps 5803/9216 at 8/9, 439/128 at 2. -/
theorem box_2_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ eacd (1/16 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea eacd
  linarith

/-- a=2 e=4 d=3 partner ACDE(t=3) gaps 18207/2048 at 8/9, 31611/1024 at 2. -/
theorem box_2_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=4 d=4 partner ACDE(t=3) gaps 60957/4096 at 8/9, 100401/2048 at 2. -/
theorem box_2_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=5 d=0 partner ACDE(t=2) gaps 1519/1024 at 8/9, 4947/512 at 2. -/
theorem box_2_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=5 d=1 partner ACDE(t=2) gaps 2525/2048 at 8/9, 14025/1024 at 2. -/
theorem box_2_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=5 d=2 partner ACDE(t=2) gaps 3511/4096 at 8/9, 40443/2048 at 2. -/
theorem box_2_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=5 d=3 partner ACDE(t=2) gaps 2405/8192 at 8/9, 118065/4096 at 2. -/
theorem box_2_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=6 d=0 partner ACDE(t=2) gaps 15229/4096 at 8/9, 35097/2048 at 2. -/
theorem box_2_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=6 d=1 partner ACDE(t=2) gaps 26327/8192 at 8/9, 94251/4096 at 2. -/
theorem box_2_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=6 d=2 partner ACDE(t=2) gaps 40261/16384 at 8/9, 260673/8192 at 2. -/
theorem box_2_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=7 d=0 partner ACDE(t=2) gaps 116887/16384 at 8/9, 232971/8192 at 2. -/
theorem box_2_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=7 d=1 partner ACDE(t=2) gaps 205829/32768 at 8/9, 608097/16384 at 2. -/
theorem box_2_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=2 e=8 d=0 partner ACDE(t=2) gaps 806533/65536 at 8/9, 1489569/32768 at 2. -/
theorem box_2_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/4 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=2 d=0 partner DEAC(t=2) gaps 389/288 at 8/9, 7/4 at 2. -/
theorem box_3_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/8 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=2 d=1 partner DEAC(t=2) gaps 353/288 at 8/9, 47/32 at 2. -/
theorem box_3_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/8 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=2 d=2 partner DEAC(t=2) gaps 299/288 at 8/9, 67/64 at 2. -/
theorem box_3_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/8 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=2 d=3 partner ACDE(t=2) gaps 7/256 at 8/9, 1141/128 at 2. -/
theorem box_3_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=2 d=4 partner ACDE(t=2) gaps 581/512 at 8/9, 3983/256 at 2. -/
theorem box_3_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=2 d=5 partner ACDE(t=2) gaps 2863/1024 at 8/9, 13069/512 at 2. -/
theorem box_3_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=2 d=6 partner ACDE(t=2) gaps 10829/2048 at 8/9, 41447/1024 at 2. -/
theorem box_3_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/8 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=3 d=0 partner DEAC(t=2) gaps 877/576 at 8/9, 113/64 at 2. -/
theorem box_3_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/16 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=3 d=1 partner DEAC(t=2) gaps 715/576 at 8/9, 145/128 at 2. -/
theorem box_3_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/16 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=3 d=2 partner DEAC(t=2) gaps 59/72 at 8/9, 47/256 at 2. -/
theorem box_3_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/16 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=3 d=3 partner ACDE(t=2) gaps 525/1024 at 8/9, 7525/512 at 2. -/
theorem box_3_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=3 d=4 partner ACDE(t=2) gaps 3399/2048 at 8/9, 24527/1024 at 2. -/
theorem box_3_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=3 d=5 partner ACDE(t=2) gaps 13845/4096 at 8/9, 77485/2048 at 2. -/
theorem box_3_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=4 d=0 partner DEAC(t=2) gaps 2015/1152 at 8/9, 445/256 at 2. -/
theorem box_3_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=3 e=4 d=1 partner ACDE(t=2) gaps 15/1024 at 8/9, 4555/512 at 2. -/
theorem box_3_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=4 d=2 partner ACDE(t=2) gaps 1245/2048 at 8/9, 15185/1024 at 2. -/
theorem box_3_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=4 d=3 partner ACDE(t=2) gaps 6135/4096 at 8/9, 48595/2048 at 2. -/
theorem box_3_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=4 d=4 partner ACDE(t=2) gaps 23205/8192 at 8/9, 151865/4096 at 2. -/
theorem box_3_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=5 d=0 partner ACDE(t=2) gaps 1551/2048 at 8/9, 10163/1024 at 2. -/
theorem box_3_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=5 d=1 partner ACDE(t=2) gaps 5181/4096 at 8/9, 32233/2048 at 2. -/
theorem box_3_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=5 d=2 partner ACDE(t=2) gaps 16599/8192 at 8/9, 100187/4096 at 2. -/
theorem box_3_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=5 d=3 partner ACDE(t=2) gaps 51909/16384 at 8/9, 307537/8192 at 2. -/
theorem box_3_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=6 d=0 partner ACDE(t=2) gaps 20541/8192 at 8/9, 71513/4096 at 2. -/
theorem box_3_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=6 d=1 partner ACDE(t=2) gaps 52503/16384 at 8/9, 213739/8192 at 2. -/
theorem box_3_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=6 d=2 partner ACDE(t=2) gaps 139269/32768 at 8/9, 639617/16384 at 2. -/
theorem box_3_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=7 d=0 partner ACDE(t=2) gaps 169239/32768 at 8/9, 471947/16384 at 2. -/
theorem box_3_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=7 d=1 partner ACDE(t=2) gaps 403845/65536 at 8/9, 1365985/32768 at 2. -/
theorem box_3_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=3 e=8 d=0 partner ACDE(t=2) gaps 1202565/131072 at 8/9, 3005345/65536 at 2. -/
theorem box_3_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/8 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=2 d=0 partner DEAC(t=2) gaps 805/576 at 8/9, 15/8 at 2. -/
theorem box_4_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/16 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=2 d=1 partner DEAC(t=2) gaps 769/576 at 8/9, 111/64 at 2. -/
theorem box_4_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/16 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=2 d=2 partner DEAC(t=2) gaps 715/576 at 8/9, 195/128 at 2. -/
theorem box_4_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/16 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=2 d=3 partner ACDE(t=2) gaps 15/512 at 8/9, 2445/256 at 2. -/
theorem box_4_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=2 d=4 partner ACDE(t=2) gaps 1245/1024 at 8/9, 8535/512 at 2. -/
theorem box_4_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=2 d=5 partner ACDE(t=2) gaps 6135/2048 at 8/9, 28005/1024 at 2. -/
theorem box_4_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=2 d=6 partner ACDE(t=2) gaps 23205/4096 at 8/9, 88815/2048 at 2. -/
theorem box_4_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/16 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=3 d=0 partner DEAC(t=2) gaps 1709/1152 at 8/9, 241/128 at 2. -/
theorem box_4_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=3 d=1 partner DEAC(t=2) gaps 1547/1152 at 8/9, 401/256 at 2. -/
theorem box_4_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=3 d=2 partner DEAC(t=2) gaps 163/144 at 8/9, 559/512 at 2. -/
theorem box_4_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=3 d=3 partner ACDE(t=2) gaps 1853/2048 at 8/9, 16629/1024 at 2. -/
theorem box_4_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=3 d=4 partner ACDE(t=2) gaps 9943/4096 at 8/9, 54399/2048 at 2. -/
theorem box_4_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=3 d=5 partner ACDE(t=2) gaps 38597/8192 at 8/9, 172221/4096 at 2. -/
theorem box_4_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=4 d=0 partner DEAC(t=2) gaps 3679/2304 at 8/9, 957/512 at 2. -/
theorem box_4_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=4 e=4 d=1 partner ACDE(t=2) gaps 47/2048 at 8/9, 9771/1024 at 2. -/
theorem box_4_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=4 d=2 partner ACDE(t=2) gaps 3901/4096 at 8/9, 33393/2048 at 2. -/
theorem box_4_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=4 d=3 partner ACDE(t=2) gaps 19223/8192 at 8/9, 108339/4096 at 2. -/
theorem box_4_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=4 d=4 partner ACDE(t=2) gaps 72709/16384 at 8/9, 341337/8192 at 2. -/
theorem box_4_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=5 d=0 partner ACDE(t=2) gaps 1615/4096 at 8/9, 20595/2048 at 2. -/
theorem box_4_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=5 d=1 partner ACDE(t=2) gaps 10493/8192 at 8/9, 68649/4096 at 2. -/
theorem box_4_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=5 d=2 partner ACDE(t=2) gaps 42775/16384 at 8/9, 219675/8192 at 2. -/
theorem box_4_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=5 d=3 partner ACDE(t=2) gaps 150917/32768 at 8/9, 686481/16384 at 2. -/
theorem box_4_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=6 d=0 partner ACDE(t=2) gaps 31165/16384 at 8/9, 144345/8192 at 2. -/
theorem box_4_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=6 d=1 partner ACDE(t=2) gaps 104855/32768 at 8/9, 452715/16384 at 2. -/
theorem box_4_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=6 d=2 partner ACDE(t=2) gaps 337285/65536 at 8/9, 1397505/32768 at 2. -/
theorem box_4_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=7 d=0 partner ACDE(t=2) gaps 273943/65536 at 8/9, 949899/32768 at 2. -/
theorem box_4_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=7 d=1 partner ACDE(t=2) gaps 799877/131072 at 8/9, 2881761/65536 at 2. -/
theorem box_4_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=4 e=8 d=0 partner ACDE(t=2) gaps 1994629/262144 at 8/9, 6036897/131072 at 2. -/
theorem box_4_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/16 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=2 d=0 partner DEAC(t=2) gaps 1637/1152 at 8/9, 31/16 at 2. -/
theorem box_5_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=2 d=1 partner DEAC(t=2) gaps 1601/1152 at 8/9, 239/128 at 2. -/
theorem box_5_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=2 d=2 partner DEAC(t=2) gaps 1547/1152 at 8/9, 451/256 at 2. -/
theorem box_5_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/32 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=2 d=3 partner ACDE(t=2) gaps 31/1024 at 8/9, 5053/512 at 2. -/
theorem box_5_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=2 d=4 partner ACDE(t=2) gaps 2573/2048 at 8/9, 17639/1024 at 2. -/
theorem box_5_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=2 d=5 partner ACDE(t=2) gaps 12679/4096 at 8/9, 57877/2048 at 2. -/
theorem box_5_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=2 d=6 partner ACDE(t=2) gaps 47957/8192 at 8/9, 183551/4096 at 2. -/
theorem box_5_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/32 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=3 d=0 partner DEAC(t=2) gaps 3373/2304 at 8/9, 497/256 at 2. -/
theorem box_5_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=3 d=1 partner DEAC(t=2) gaps 3211/2304 at 8/9, 913/512 at 2. -/
theorem box_5_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=3 d=2 partner DEAC(t=2) gaps 371/288 at 8/9, 1583/1024 at 2. -/
theorem box_5_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=3 d=3 partner ACDE(t=2) gaps 4509/4096 at 8/9, 34837/2048 at 2. -/
theorem box_5_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=3 d=4 partner ACDE(t=2) gaps 23031/8192 at 8/9, 114143/4096 at 2. -/
theorem box_5_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=3 d=5 partner ACDE(t=2) gaps 88101/16384 at 8/9, 361693/8192 at 2. -/
theorem box_5_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=4 d=0 partner DEAC(t=2) gaps 7007/4608 at 8/9, 1981/1024 at 2. -/
theorem box_5_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=5 e=4 d=1 partner ACDE(t=2) gaps 111/4096 at 8/9, 20203/2048 at 2. -/
theorem box_5_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=4 d=2 partner ACDE(t=2) gaps 9213/8192 at 8/9, 69809/4096 at 2. -/
theorem box_5_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=4 d=3 partner ACDE(t=2) gaps 45399/16384 at 8/9, 227827/8192 at 2. -/
theorem box_5_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=4 d=4 partner ACDE(t=2) gaps 171717/32768 at 8/9, 720281/16384 at 2. -/
theorem box_5_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=5 d=0 partner ACDE(t=2) gaps 1743/8192 at 8/9, 41459/4096 at 2. -/
theorem box_5_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=5 d=1 partner ACDE(t=2) gaps 21117/16384 at 8/9, 141481/8192 at 2. -/
theorem box_5_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=5 d=2 partner ACDE(t=2) gaps 95127/32768 at 8/9, 458651/16384 at 2. -/
theorem box_5_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=5 d=3 partner ACDE(t=2) gaps 348933/65536 at 8/9, 1444369/32768 at 2. -/
theorem box_5_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=6 d=0 partner ACDE(t=2) gaps 52413/32768 at 8/9, 290009/16384 at 2. -/
theorem box_5_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=6 d=1 partner ACDE(t=2) gaps 209559/65536 at 8/9, 930667/32768 at 2. -/
theorem box_5_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=6 d=2 partner ACDE(t=2) gaps 733317/131072 at 8/9, 2913281/65536 at 2. -/
theorem box_5_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=7 d=0 partner ACDE(t=2) gaps 483351/131072 at 8/9, 1905803/65536 at 2. -/
theorem box_5_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=7 d=1 partner ACDE(t=2) gaps 1591941/262144 at 8/9, 5913313/131072 at 2. -/
theorem box_5_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=5 e=8 d=0 partner ACDE(t=2) gaps 3578757/524288 at 8/9, 12100001/262144 at 2. -/
theorem box_5_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/32 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/2048 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=2 d=0 partner DEAC(t=2) gaps 3301/2304 at 8/9, 63/32 at 2. -/
theorem box_6_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=2 d=1 partner DEAC(t=2) gaps 3265/2304 at 8/9, 495/256 at 2. -/
theorem box_6_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=2 d=2 partner DEAC(t=2) gaps 3211/2304 at 8/9, 963/512 at 2. -/
theorem box_6_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/64 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=2 d=3 partner ACDE(t=2) gaps 63/2048 at 8/9, 10269/1024 at 2. -/
theorem box_6_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=2 d=4 partner ACDE(t=2) gaps 5229/4096 at 8/9, 35847/2048 at 2. -/
theorem box_6_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=2 d=5 partner ACDE(t=2) gaps 25767/8192 at 8/9, 117621/4096 at 2. -/
theorem box_6_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=2 d=6 partner ACDE(t=2) gaps 97461/16384 at 8/9, 373023/8192 at 2. -/
theorem box_6_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/64 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=3 d=0 partner DEAC(t=2) gaps 6701/4608 at 8/9, 1009/512 at 2. -/
theorem box_6_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=3 d=1 partner DEAC(t=2) gaps 6539/4608 at 8/9, 1937/1024 at 2. -/
theorem box_6_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=3 d=2 partner DEAC(t=2) gaps 787/576 at 8/9, 3631/2048 at 2. -/
theorem box_6_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=3 d=3 partner ACDE(t=2) gaps 9821/8192 at 8/9, 71253/4096 at 2. -/
theorem box_6_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=3 d=4 partner ACDE(t=2) gaps 49207/16384 at 8/9, 233631/8192 at 2. -/
theorem box_6_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=3 d=5 partner ACDE(t=2) gaps 187109/32768 at 8/9, 740637/16384 at 2. -/
theorem box_6_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=4 d=0 partner DEAC(t=2) gaps 13663/9216 at 8/9, 4029/2048 at 2. -/
theorem box_6_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ deac (1/256 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=6 e=4 d=1 partner ACDE(t=2) gaps 239/8192 at 8/9, 41067/4096 at 2. -/
theorem box_6_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=4 d=2 partner ACDE(t=2) gaps 19837/16384 at 8/9, 142641/8192 at 2. -/
theorem box_6_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=4 d=3 partner ACDE(t=2) gaps 97751/32768 at 8/9, 466803/16384 at 2. -/
theorem box_6_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=4 d=4 partner ACDE(t=2) gaps 369733/65536 at 8/9, 1478169/32768 at 2. -/
theorem box_6_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=5 d=0 partner ACDE(t=2) gaps 1999/16384 at 8/9, 83187/8192 at 2. -/
theorem box_6_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=5 d=1 partner ACDE(t=2) gaps 42365/32768 at 8/9, 287145/16384 at 2. -/
theorem box_6_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=5 d=2 partner ACDE(t=2) gaps 199831/65536 at 8/9, 936603/32768 at 2. -/
theorem box_6_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=5 d=3 partner ACDE(t=2) gaps 744965/131072 at 8/9, 2960145/65536 at 2. -/
theorem box_6_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=6 d=0 partner ACDE(t=2) gaps 94909/65536 at 8/9, 581337/32768 at 2. -/
theorem box_6_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=6 d=1 partner ACDE(t=2) gaps 418967/131072 at 8/9, 1886571/65536 at 2. -/
theorem box_6_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=6 d=2 partner ACDE(t=2) gaps 1525381/262144 at 8/9, 5944833/131072 at 2. -/
theorem box_6_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=7 d=0 partner ACDE(t=2) gaps 902167/262144 at 8/9, 3817611/131072 at 2. -/
theorem box_6_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/2048 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=7 d=1 partner ACDE(t=2) gaps 3176069/524288 at 8/9, 11976417/262144 at 2. -/
theorem box_6_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/2048 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=6 e=8 d=0 partner ACDE(t=2) gaps 6747013/1048576 at 8/9, 24226209/524288 at 2. -/
theorem box_6_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/64 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/4096 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=2 d=0 partner DEAC(t=2) gaps 6629/4608 at 8/9, 127/64 at 2. -/
theorem box_7_2_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (1 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=7 e=2 d=1 partner DEAC(t=2) gaps 6593/4608 at 8/9, 1007/512 at 2. -/
theorem box_7_2_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=7 e=2 d=2 partner DEAC(t=2) gaps 6539/4608 at 8/9, 1987/1024 at 2. -/
theorem box_7_2_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c
      ≤ deac (1/128 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=7 e=2 d=3 partner ACDE(t=2) gaps 127/4096 at 8/9, 20701/2048 at 2. -/
theorem box_7_2_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=2 d=4 partner ACDE(t=2) gaps 10541/8192 at 8/9, 72263/4096 at 2. -/
theorem box_7_2_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=2 d=5 partner ACDE(t=2) gaps 51943/16384 at 8/9, 237109/8192 at 2. -/
theorem box_7_2_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=2 d=6 partner ACDE(t=2) gaps 196469/32768 at 8/9, 751967/16384 at 2. -/
theorem box_7_2_6 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c
      ≤ acde (1/128 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=3 d=0 partner DEAC(t=2) gaps 13357/9216 at 8/9, 2033/1024 at 2. -/
theorem box_7_3_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/4 : ℝ) (1 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/256 : ℝ) (1/2 : ℝ) (3/2 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=7 e=3 d=1 partner DEAC(t=2) gaps 13195/9216 at 8/9, 3985/2048 at 2. -/
theorem box_7_3_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/4 : ℝ) (3/2 : ℝ) (27/8 : ℝ) c
      ≤ deac (1/256 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=7 e=3 d=2 partner ACDE(t=2) gaps 111/8192 at 8/9, 41303/4096 at 2. -/
theorem box_7_3_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/4 : ℝ) (9/4 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=3 d=3 partner ACDE(t=2) gaps 20445/16384 at 8/9, 144085/8192 at 2. -/
theorem box_7_3_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/4 : ℝ) (27/8 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=3 d=4 partner ACDE(t=2) gaps 101559/32768 at 8/9, 472607/16384 at 2. -/
theorem box_7_3_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/4 : ℝ) (81/16 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=3 d=5 partner ACDE(t=2) gaps 385125/65536 at 8/9, 1498525/32768 at 2. -/
theorem box_7_3_5 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/4 : ℝ) (243/32 : ℝ) (27/8 : ℝ) c
      ≤ acde (1/256 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=4 d=0 partner DEAC(t=2) gaps 26975/18432 at 8/9, 8125/4096 at 2. -/
theorem box_7_4_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/8 : ℝ) (1 : ℝ) (81/16 : ℝ) c
      ≤ deac (1/512 : ℝ) (1/2 : ℝ) (9/4 : ℝ) (9/4 : ℝ) c := by
  unfold cdea deac
  linarith

/-- a=7 e=4 d=1 partner ACDE(t=2) gaps 495/16384 at 8/9, 82795/8192 at 2. -/
theorem box_7_4_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/8 : ℝ) (3/2 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=4 d=2 partner ACDE(t=2) gaps 41085/32768 at 8/9, 288305/16384 at 2. -/
theorem box_7_4_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/8 : ℝ) (9/4 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=4 d=3 partner ACDE(t=2) gaps 202455/65536 at 8/9, 944755/32768 at 2. -/
theorem box_7_4_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/8 : ℝ) (27/8 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=4 d=4 partner ACDE(t=2) gaps 765765/131072 at 8/9, 2993945/65536 at 2. -/
theorem box_7_4_4 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/8 : ℝ) (81/16 : ℝ) (81/16 : ℝ) c
      ≤ acde (1/512 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=5 d=0 partner ACDE(t=2) gaps 2511/32768 at 8/9, 166643/16384 at 2. -/
theorem box_7_5_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/16 : ℝ) (1 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (27/8 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=5 d=1 partner ACDE(t=2) gaps 84861/65536 at 8/9, 578473/32768 at 2. -/
theorem box_7_5_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/16 : ℝ) (3/2 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=5 d=2 partner ACDE(t=2) gaps 409239/131072 at 8/9, 1892507/65536 at 2. -/
theorem box_7_5_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/16 : ℝ) (9/4 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=5 d=3 partner ACDE(t=2) gaps 1537029/262144 at 8/9, 5991697/131072 at 2. -/
theorem box_7_5_3 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/16 : ℝ) (27/8 : ℝ) (243/32 : ℝ) c
      ≤ acde (1/1024 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=6 d=0 partner ACDE(t=2) gaps 179901/131072 at 8/9, 1163993/65536 at 2. -/
theorem box_7_6_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/32 : ℝ) (1 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/2048 : ℝ) (1/2 : ℝ) (81/16 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=6 d=1 partner ACDE(t=2) gaps 837783/262144 at 8/9, 3798379/131072 at 2. -/
theorem box_7_6_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/32 : ℝ) (3/2 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/2048 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=6 d=2 partner ACDE(t=2) gaps 3109509/524288 at 8/9, 12007937/262144 at 2. -/
theorem box_7_6_2 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/32 : ℝ) (9/4 : ℝ) (729/64 : ℝ) c
      ≤ acde (1/2048 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=7 d=0 partner ACDE(t=2) gaps 1739799/524288 at 8/9, 7641227/262144 at 2. -/
theorem box_7_7_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/64 : ℝ) (1 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/4096 : ℝ) (1/2 : ℝ) (243/32 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=7 d=1 partner ACDE(t=2) gaps 6344325/1048576 at 8/9, 24102625/524288 at 2. -/
theorem box_7_7_1 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/64 : ℝ) (3/2 : ℝ) (2187/128 : ℝ) c
      ≤ acde (1/4096 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

/-- a=7 e=8 d=0 partner ACDE(t=2) gaps 13083525/2097152 at 8/9, 48478625/1048576 at 2. -/
theorem box_7_8_0 {c : ℝ} (hc1 : 8/9 ≤ c) (hc2 : c ≤ 2) :
    cdea (1/128 : ℝ) (1/128 : ℝ) (1 : ℝ) (6561/256 : ℝ) c
      ≤ acde (1/8192 : ℝ) (1/2 : ℝ) (729/64 : ℝ) (9/4 : ℝ) c := by
  unfold cdea acde
  linarith

end CollatzConjecture.CdeaDeltaNegOneBox
