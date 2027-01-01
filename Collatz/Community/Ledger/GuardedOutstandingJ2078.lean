set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2078.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2078, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2078 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2078.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2078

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










/-- Cell 0 at j = 2078: u = 0 + 2078*2 = 4156, B = 2393938, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2393938 = 1 ∧ iter 96 21545441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2393938 ↔ P 21545441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 344. -/
theorem cell0_meet : iter 73 2393938 = iter 73 21545441 := by
  decide +kernel
/-- Cell 1 at j = 2078: u = 1 + 2078*4 = 8313, B = 4788370, arrivals 97/154. -/
theorem cell1_arrivals :
    iter 97 4788370 = 1 ∧ iter 154 43095329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4788370 ↔ P 43095329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4788370 ≠ iter k 43095329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2078: u = 7 + 2078*8 = 16631, B = 9579538, arrivals 147/174. -/
theorem cell2_arrivals :
    iter 147 9579538 = 1 ∧ iter 174 86215841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9579538 ↔ P 86215841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9579538 ≠ iter k 86215841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2078: u = 11 + 2078*16 = 33259, B = 19157266, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 19157266 = 1 ∧ iter 129 172415393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19157266 ↔ P 172415393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 1618220. -/
theorem cell3_meet : iter 21 19157266 = iter 21 172415393 := by
  decide +kernel
/-- Cell 4 at j = 2078: u = 19 + 2078*32 = 66515, B = 38312722, arrivals 111/100. -/
theorem cell4_arrivals :
    iter 111 38312722 = 1 ∧ iter 100 344814497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38312722 ↔ P 344814497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38312722 ≠ iter k 344814497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2078: u = 3 + 2078*64 = 132995, B = 76605202, arrivals 101/177. -/
theorem cell5_arrivals :
    iter 101 76605202 = 1 ∧ iter 177 689446817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76605202 ↔ P 689446817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 76605202 = iter 176 689446817 := by
  decide +kernel
/-- Cell 6 at j = 2078: u = 99 + 2078*128 = 266083, B = 153263890, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 153263890 = 1 ∧ iter 178 1379375009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153263890 ↔ P 1379375009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 7282262. -/
theorem cell6_meet : iter 25 153263890 = iter 25 1379375009 := by
  decide +kernel
/-- Cell 7 at j = 2078: u = 35 + 2078*256 = 532003, B = 306433810, arrivals 106/179. -/
theorem cell7_arrivals :
    iter 106 306433810 = 1 ∧ iter 179 2757904289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306433810 ↔ P 2757904289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 306433810 ≠ iter k 2757904289 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2078: u = 419 + 2078*512 = 1064355, B = 613068562, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 613068562 = 1 ∧ iter 107 5517617057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613068562 ↔ P 5517617057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 69048092. -/
theorem cell8_meet : iter 19 613068562 = iter 19 5517617057 := by
  decide +kernel
/-- Cell 9 at j = 2078: u = 675 + 2078*1024 = 2128547, B = 1226043154, arrivals 181/157. -/
theorem cell9_arrivals :
    iter 181 1226043154 = 1 ∧ iter 157 11034388385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226043154 ↔ P 11034388385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1226043154 = iter 180 11034388385 := by
  decide +kernel
/-- Cell 10 at j = 2078: u = 163 + 2078*2048 = 4255907, B = 2451402514, arrivals 163/163. -/
theorem cell10_arrivals :
    iter 163 2451402514 = 1 ∧ iter 163 22062622625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2451402514 ↔ P 22062622625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 290. -/
theorem cell10_meet : iter 88 2451402514 = iter 88 22062622625 := by
  decide +kernel
/-- Cell 11 at j = 2078: u = 1187 + 2078*4096 = 8512675, B = 4903300882, arrivals 210/202. -/
theorem cell11_arrivals :
    iter 210 4903300882 = 1 ∧ iter 202 44129707937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4903300882 ↔ P 44129707937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 4903300882 = iter 209 44129707937 := by
  decide +kernel
/-- Cell 12 at j = 2078: u = 7331 + 2078*8192 = 17030307, B = 9809456914, arrivals 165/165. -/
theorem cell12_arrivals :
    iter 165 9809456914 = 1 ∧ iter 165 88285112225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9809456914 ↔ P 88285112225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 63, value 72992. -/
theorem cell12_meet : iter 63 9809456914 = iter 63 88285112225 := by
  decide +kernel
/-- Cell 13 at j = 2078: u = 3235 + 2078*16384 = 34049187, B = 19612331794, arrivals 361/361. -/
theorem cell13_arrivals :
    iter 361 19612331794 = 1 ∧ iter 361 176510986145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19612331794 ↔ P 176510986145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 194987. -/
theorem cell13_meet : iter 145 19612331794 = iter 145 176510986145 := by
  decide +kernel
/-- Cell 14 at j = 2078: u = 11427 + 2078*32768 = 68103331, B = 39227518738, arrivals 167/113. -/
theorem cell14_arrivals :
    iter 167 39227518738 = 1 ∧ iter 113 353047668641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39227518738 ↔ P 353047668641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 39227518738 = iter 166 353047668641 := by
  decide +kernel
/-- Cell 16 at j = 2078: u = 27811 + 2078*131072 = 272395427, B = 156899766034, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 156899766034 = 1 ∧ iter 188 1412097894305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156899766034 ↔ P 1412097894305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 701279. -/
theorem cell16_meet : iter 78 156899766034 = iter 78 1412097894305 := by
  decide +kernel
/-- Cell 17 at j = 2078: u = 224419 + 2078*262144 = 544959651, B = 313896759058, arrivals 116/227. -/
theorem cell17_arrivals :
    iter 116 313896759058 = 1 ∧ iter 227 2825070831521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313896759058 ↔ P 2825070831521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 313896759058 ≠ iter k 2825070831521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2078: u = 93347 + 2078*524288 = 1089563811, B = 627588755218, arrivals 190/166. -/
theorem cell18_arrivals :
    iter 190 627588755218 = 1 ∧ iter 166 5648298796961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627588755218 ↔ P 5648298796961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 627588755218 = iter 189 5648298796961 := by
  decide +kernel
/-- Cell 28 at j = 2078: u = 409824419 + 2078*452984832 = 941712305315, B = 542426287861522, arrivals 203/244. -/
theorem cell28_arrivals :
    iter 203 542426287861522 = 1 ∧ iter 244 4881836590753697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542426287861522 ↔ P 4881836590753697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 542426287861522 ≠ iter k 4881836590753697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2078: [1, 2, 4, 7, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4788370 ≠ iter k 43095329 ∧
    iter k 9579538 ≠ iter k 86215841 ∧
    iter k 38312722 ≠ iter k 344814497 ∧
    iter k 306433810 ≠ iter k 2757904289 ∧
    iter k 313896759058 ≠ iter k 2825070831521 ∧
    iter k 542426287861522 ≠ iter k 4881836590753697 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2078
