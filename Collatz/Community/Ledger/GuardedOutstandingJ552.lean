set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 552.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 552, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 552 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 552.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ552

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 552: u = 0 + 552*2 = 1104, B = 635986, arrivals 86/102. -/
theorem cell0_arrivals :
    iter 86 635986 = 1 ∧ iter 102 5723873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635986 ↔ P 5723873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 635986 = iter 101 5723873 := by
  decide +kernel
/-- Cell 1 at j = 552: u = 1 + 552*4 = 2209, B = 1272466, arrivals 141/114. -/
theorem cell1_arrivals :
    iter 141 1272466 = 1 ∧ iter 114 11452193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1272466 ↔ P 11452193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1272466 ≠ iter k 11452193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 552: u = 7 + 552*8 = 4423, B = 2547730, arrivals 58/161. -/
theorem cell2_arrivals :
    iter 58 2547730 = 1 ∧ iter 161 22929569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2547730 ↔ P 22929569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2547730 ≠ iter k 22929569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 552: u = 11 + 552*16 = 8843, B = 5093650, arrivals 116/162. -/
theorem cell3_arrivals :
    iter 116 5093650 = 1 ∧ iter 162 45842849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5093650 ↔ P 45842849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 5093650 = iter 161 45842849 := by
  decide +kernel
/-- Cell 4 at j = 552: u = 19 + 552*32 = 17683, B = 10185490, arrivals 109/87. -/
theorem cell4_arrivals :
    iter 109 10185490 = 1 ∧ iter 87 91669409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10185490 ↔ P 91669409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 10185490 = iter 108 91669409 := by
  decide +kernel
/-- Cell 5 at j = 552: u = 3 + 552*64 = 35331, B = 20350738, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 20350738 = 1 ∧ iter 107 183156641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20350738 ↔ P 183156641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 692. -/
theorem cell5_meet : iter 83 20350738 = iter 83 183156641 := by
  decide +kernel
/-- Cell 6 at j = 552: u = 99 + 552*128 = 70755, B = 40754962, arrivals 165/138. -/
theorem cell6_arrivals :
    iter 165 40754962 = 1 ∧ iter 138 366794657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40754962 ↔ P 366794657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 40754962 ≠ iter k 366794657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 552: u = 35 + 552*256 = 141347, B = 81415954, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 81415954 = 1 ∧ iter 120 732743585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81415954 ↔ P 732743585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8150789. -/
theorem cell7_meet : iter 16 81415954 = iter 16 732743585 := by
  decide +kernel
/-- Cell 8 at j = 552: u = 419 + 552*512 = 283043, B = 163032850, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 163032850 = 1 ∧ iter 148 1467295649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163032850 ↔ P 1467295649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 12241271. -/
theorem cell8_meet : iter 18 163032850 = iter 18 1467295649 := by
  decide +kernel
/-- Cell 9 at j = 552: u = 675 + 552*1024 = 565923, B = 325971730, arrivals 149/149. -/
theorem cell9_arrivals :
    iter 149 325971730 = 1 ∧ iter 149 2933745569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325971730 ↔ P 2933745569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 2178056. -/
theorem cell9_meet : iter 31 325971730 = iter 31 2933745569 := by
  decide +kernel
/-- Cell 10 at j = 552: u = 163 + 552*2048 = 1130659, B = 651259666, arrivals 96/150. -/
theorem cell10_arrivals :
    iter 96 651259666 = 1 ∧ iter 150 5861336993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651259666 ↔ P 5861336993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 651259666 = iter 149 5861336993 := by
  decide +kernel
/-- Cell 11 at j = 552: u = 1187 + 552*4096 = 2262179, B = 1303015186, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 1303015186 = 1 ∧ iter 151 11727136673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1303015186 ↔ P 11727136673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 459128. -/
theorem cell11_meet : iter 40 1303015186 = iter 40 11727136673 := by
  decide +kernel
/-- Cell 12 at j = 552: u = 7331 + 552*8192 = 4529315, B = 2608885522, arrivals 144/217. -/
theorem cell12_arrivals :
    iter 144 2608885522 = 1 ∧ iter 217 23479969697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2608885522 ↔ P 23479969697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2608885522 ≠ iter k 23479969697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 552: u = 3235 + 552*16384 = 9047203, B = 5211189010, arrivals 153/172. -/
theorem cell13_arrivals :
    iter 153 5211189010 = 1 ∧ iter 172 46900701089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5211189010 ↔ P 46900701089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5211189010 ≠ iter k 46900701089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 552: u = 11427 + 552*32768 = 18099363, B = 10425233170, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 10425233170 = 1 ∧ iter 154 93827098529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10425233170 ↔ P 93827098529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 2324576. -/
theorem cell14_meet : iter 47 10425233170 = iter 47 93827098529 := by
  decide +kernel
/-- Cell 16 at j = 552: u = 27811 + 552*131072 = 72379555, B = 41690623762, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 41690623762 = 1 ∧ iter 175 375215613857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41690623762 ↔ P 375215613857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 91, value 49754. -/
theorem cell16_meet : iter 91 41690623762 = iter 91 375215613857 := by
  decide +kernel
/-- Cell 17 at j = 552: u = 224419 + 552*262144 = 144927907, B = 83478474514, arrivals 111/122. -/
theorem cell17_arrivals :
    iter 111 83478474514 = 1 ∧ iter 122 751306270625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83478474514 ↔ P 751306270625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 83478474514 ≠ iter k 751306270625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 552: u = 93347 + 552*524288 = 289500323, B = 166752186130, arrivals 177/177. -/
theorem cell18_arrivals :
    iter 177 166752186130 = 1 ∧ iter 177 1500769675169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166752186130 ↔ P 1500769675169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 18407. -/
theorem cell18_meet : iter 77 166752186130 = iter 77 1500769675169 := by
  decide +kernel
/-- Cell 28 at j = 552: u = 409824419 + 552*452984832 = 250457451683, B = 144263492169490, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 144263492169490 = 1 ∧ iter 201 1298371429525409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144263492169490 ↔ P 1298371429525409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 67776312404. -/
theorem cell28_meet : iter 38 144263492169490 = iter 38 1298371429525409 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 552: [1, 2, 6, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1272466 ≠ iter k 11452193 ∧
    iter k 2547730 ≠ iter k 22929569 ∧
    iter k 40754962 ≠ iter k 366794657 ∧
    iter k 2608885522 ≠ iter k 23479969697 ∧
    iter k 5211189010 ≠ iter k 46900701089 ∧
    iter k 83478474514 ≠ iter k 751306270625 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ552
