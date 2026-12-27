set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 643.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 643, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 643 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 643.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ643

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










/-- Cell 0 at j = 643: u = 0 + 643*2 = 1286, B = 740818, arrivals 183/183. -/
theorem cell0_arrivals :
    iter 183 740818 = 1 ∧ iter 183 6667361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740818 ↔ P 6667361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 142721. -/
theorem cell0_meet : iter 42 740818 = iter 42 6667361 := by
  decide +kernel
/-- Cell 1 at j = 643: u = 1 + 643*4 = 2573, B = 1482130, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 1482130 = 1 ∧ iter 81 13339169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1482130 ↔ P 13339169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 37604. -/
theorem cell1_meet : iter 37 1482130 = iter 37 13339169 := by
  decide +kernel
/-- Cell 2 at j = 643: u = 7 + 643*8 = 5151, B = 2967058, arrivals 66/139. -/
theorem cell2_arrivals :
    iter 66 2967058 = 1 ∧ iter 139 26703521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2967058 ↔ P 26703521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2967058 ≠ iter k 26703521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 643: u = 11 + 643*16 = 10299, B = 5932306, arrivals 129/113. -/
theorem cell3_arrivals :
    iter 129 5932306 = 1 ∧ iter 113 53390753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5932306 ↔ P 53390753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 5932306 = iter 128 53390753 := by
  decide +kernel
/-- Cell 4 at j = 643: u = 19 + 643*32 = 20595, B = 11862802, arrivals 98/84. -/
theorem cell4_arrivals :
    iter 98 11862802 = 1 ∧ iter 84 106765217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11862802 ↔ P 106765217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 2. -/
theorem cell4_meet : iter 97 11862802 = iter 97 106765217 := by
  decide +kernel
/-- Cell 5 at j = 643: u = 3 + 643*64 = 41155, B = 23705362, arrivals 188/131. -/
theorem cell5_arrivals :
    iter 188 23705362 = 1 ∧ iter 131 213348257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23705362 ↔ P 213348257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23705362 ≠ iter k 213348257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 643: u = 99 + 643*128 = 82403, B = 47464210, arrivals 116/100. -/
theorem cell6_arrivals :
    iter 116 47464210 = 1 ∧ iter 100 427177889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47464210 ↔ P 427177889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 115, value 2. -/
theorem cell6_meet : iter 115 47464210 = iter 115 427177889 := by
  decide +kernel
/-- Cell 7 at j = 643: u = 35 + 643*256 = 164643, B = 94834450, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 94834450 = 1 ∧ iter 87 853510049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94834450 ↔ P 853510049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 180650. -/
theorem cell7_meet : iter 55 94834450 = iter 55 853510049 := by
  decide +kernel
/-- Cell 8 at j = 643: u = 419 + 643*512 = 329635, B = 189869842, arrivals 99/102. -/
theorem cell8_arrivals :
    iter 99 189869842 = 1 ∧ iter 102 1708828577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189869842 ↔ P 1708828577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 189869842 ≠ iter k 1708828577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 643: u = 675 + 643*1024 = 659107, B = 379645714, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 379645714 = 1 ∧ iter 103 3416811425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379645714 ↔ P 3416811425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 1910. -/
theorem cell9_meet : iter 81 379645714 = iter 81 3416811425 := by
  decide +kernel
/-- Cell 10 at j = 643: u = 163 + 643*2048 = 1317027, B = 758607634, arrivals 93/93. -/
theorem cell10_arrivals :
    iter 93 758607634 = 1 ∧ iter 93 6827468705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758607634 ↔ P 6827468705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 75179. -/
theorem cell10_meet : iter 45 758607634 = iter 45 6827468705 := by
  decide +kernel
/-- Cell 11 at j = 643: u = 1187 + 643*4096 = 2634915, B = 1517711122, arrivals 105/156. -/
theorem cell11_arrivals :
    iter 105 1517711122 = 1 ∧ iter 156 13659400097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1517711122 ↔ P 13659400097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1517711122 ≠ iter k 13659400097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 643: u = 7331 + 643*8192 = 5274787, B = 3038277394, arrivals 214/168. -/
theorem cell12_arrivals :
    iter 214 3038277394 = 1 ∧ iter 168 27344496545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3038277394 ↔ P 27344496545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 3038277394 = iter 213 27344496545 := by
  decide +kernel
/-- Cell 13 at j = 643: u = 3235 + 643*16384 = 10538147, B = 6069972754, arrivals 288/158. -/
theorem cell13_arrivals :
    iter 288 6069972754 = 1 ∧ iter 158 54629754785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6069972754 ↔ P 54629754785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 287, value 2. -/
theorem cell13_meet : iter 287 6069972754 = iter 287 54629754785 := by
  decide +kernel
/-- Cell 14 at j = 643: u = 11427 + 643*32768 = 21081251, B = 12142800658, arrivals 108/108. -/
theorem cell14_arrivals :
    iter 108 12142800658 = 1 ∧ iter 108 109285205921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12142800658 ↔ P 109285205921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 97, value 227. -/
theorem cell14_meet : iter 97 12142800658 = iter 97 109285205921 := by
  decide +kernel
/-- Cell 16 at j = 643: u = 27811 + 643*131072 = 84307107, B = 48560893714, arrivals 218/199. -/
theorem cell16_arrivals :
    iter 218 48560893714 = 1 ∧ iter 199 437048043425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48560893714 ↔ P 437048043425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 48560893714 ≠ iter k 437048043425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 643: u = 224419 + 643*262144 = 168783011, B = 97219014418, arrivals 238/208. -/
theorem cell17_arrivals :
    iter 238 97219014418 = 1 ∧ iter 208 874971129761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97219014418 ↔ P 874971129761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 97219014418 = iter 237 874971129761 := by
  decide +kernel
/-- Cell 18 at j = 643: u = 93347 + 643*524288 = 337210531, B = 194233265938, arrivals 163/209. -/
theorem cell18_arrivals :
    iter 163 194233265938 = 1 ∧ iter 209 1748099393441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194233265938 ↔ P 1748099393441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 194233265938 = iter 208 1748099393441 := by
  decide +kernel
/-- Cell 28 at j = 643: u = 409824419 + 643*452984832 = 291679071395, B = 168007145123602, arrivals 214/152. -/
theorem cell28_arrivals :
    iter 214 168007145123602 = 1 ∧ iter 152 1512064306112417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168007145123602 ↔ P 1512064306112417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 168007145123602 = iter 213 1512064306112417 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 643: [2, 5, 8, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2967058 ≠ iter k 26703521 ∧
    iter k 23705362 ≠ iter k 213348257 ∧
    iter k 189869842 ≠ iter k 1708828577 ∧
    iter k 1517711122 ≠ iter k 13659400097 ∧
    iter k 48560893714 ≠ iter k 437048043425 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ643
