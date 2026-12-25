set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1516.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1516, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1516 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1516.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1516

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










/-- Cell 0 at j = 1516: u = 0 + 1516*2 = 3032, B = 1746514, arrivals 86/70. -/
theorem cell0_arrivals :
    iter 86 1746514 = 1 ∧ iter 70 15718625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1746514 ↔ P 15718625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 1746514 = iter 85 15718625 := by
  decide +kernel
/-- Cell 1 at j = 1516: u = 1 + 1516*4 = 6065, B = 3493522, arrivals 125/106. -/
theorem cell1_arrivals :
    iter 125 3493522 = 1 ∧ iter 106 31441697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3493522 ↔ P 31441697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3493522 ≠ iter k 31441697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1516: u = 7 + 1516*8 = 12135, B = 6989842, arrivals 99/191. -/
theorem cell2_arrivals :
    iter 99 6989842 = 1 ∧ iter 191 62908577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6989842 ↔ P 62908577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 190, value 2. -/
theorem cell2_meet : iter 190 6989842 = iter 190 62908577 := by
  decide +kernel
/-- Cell 3 at j = 1516: u = 11 + 1516*16 = 24267, B = 13977874, arrivals 192/192. -/
theorem cell3_arrivals :
    iter 192 13977874 = 1 ∧ iter 192 125800865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13977874 ↔ P 125800865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 3422. -/
theorem cell3_meet : iter 96 13977874 = iter 96 125800865 := by
  decide +kernel
/-- Cell 4 at j = 1516: u = 19 + 1516*32 = 48531, B = 27953938, arrivals 147/147. -/
theorem cell4_arrivals :
    iter 147 27953938 = 1 ∧ iter 147 251585441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27953938 ↔ P 251585441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 2241371. -/
theorem cell4_meet : iter 29 27953938 = iter 29 251585441 := by
  decide +kernel
/-- Cell 5 at j = 1516: u = 3 + 1516*64 = 97027, B = 55887634, arrivals 91/129. -/
theorem cell5_arrivals :
    iter 91 55887634 = 1 ∧ iter 129 502988705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55887634 ↔ P 502988705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 55887634 = iter 128 502988705 := by
  decide +kernel
/-- Cell 6 at j = 1516: u = 99 + 1516*128 = 194147, B = 111828754, arrivals 195/168. -/
theorem cell6_arrivals :
    iter 195 111828754 = 1 ∧ iter 168 1006458785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111828754 ↔ P 1006458785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 111828754 ≠ iter k 1006458785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1516: u = 35 + 1516*256 = 388131, B = 223563538, arrivals 215/215. -/
theorem cell7_arrivals :
    iter 215 223563538 = 1 ∧ iter 215 2012071841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223563538 ↔ P 2012071841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22381598. -/
theorem cell7_meet : iter 16 223563538 = iter 16 2012071841 := by
  decide +kernel
/-- Cell 8 at j = 1516: u = 419 + 1516*512 = 776611, B = 447328018, arrivals 151/143. -/
theorem cell8_arrivals :
    iter 151 447328018 = 1 ∧ iter 143 4025952161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447328018 ↔ P 4025952161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 150, value 2. -/
theorem cell8_meet : iter 150 447328018 = iter 150 4025952161 := by
  decide +kernel
/-- Cell 9 at j = 1516: u = 675 + 1516*1024 = 1553059, B = 894562066, arrivals 179/198. -/
theorem cell9_arrivals :
    iter 179 894562066 = 1 ∧ iter 198 8051058593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894562066 ↔ P 8051058593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 894562066 ≠ iter k 8051058593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1516: u = 163 + 1516*2048 = 3104931, B = 1788440338, arrivals 96/115. -/
theorem cell10_arrivals :
    iter 96 1788440338 = 1 ∧ iter 115 16095963041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1788440338 ↔ P 16095963041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1788440338 ≠ iter k 16095963041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1516: u = 1187 + 1516*4096 = 6210723, B = 3577376530, arrivals 116/265. -/
theorem cell11_arrivals :
    iter 116 3577376530 = 1 ∧ iter 265 32196388769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3577376530 ↔ P 32196388769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3577376530 ≠ iter k 32196388769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1516: u = 7331 + 1516*8192 = 12426403, B = 7157608210, arrivals 201/147. -/
theorem cell12_arrivals :
    iter 201 7157608210 = 1 ∧ iter 147 64418473889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7157608210 ↔ P 64418473889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7157608210 = iter 200 64418473889 := by
  decide +kernel
/-- Cell 13 at j = 1516: u = 3235 + 1516*16384 = 24841379, B = 14308634386, arrivals 221/221. -/
theorem cell13_arrivals :
    iter 221 14308634386 = 1 ∧ iter 221 128777709473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14308634386 ↔ P 128777709473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 105, value 61535. -/
theorem cell13_meet : iter 105 14308634386 = iter 105 128777709473 := by
  decide +kernel
/-- Cell 14 at j = 1516: u = 11427 + 1516*32768 = 49687715, B = 28620123922, arrivals 119/203. -/
theorem cell14_arrivals :
    iter 119 28620123922 = 1 ∧ iter 203 257581115297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28620123922 ↔ P 257581115297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 202, value 2. -/
theorem cell14_meet : iter 202 28620123922 = iter 202 257581115297 := by
  decide +kernel
/-- Cell 16 at j = 1516: u = 27811 + 1516*131072 = 198732963, B = 114470186770, arrivals 224/121. -/
theorem cell16_arrivals :
    iter 224 114470186770 = 1 ∧ iter 121 1030231680929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114470186770 ↔ P 1030231680929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114470186770 ≠ iter k 1030231680929 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1516: u = 224419 + 1516*262144 = 397634723, B = 229037600530, arrivals 149/187. -/
theorem cell17_arrivals :
    iter 149 229037600530 = 1 ∧ iter 187 2061338404769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229037600530 ↔ P 2061338404769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 229037600530 = iter 186 2061338404769 := by
  decide +kernel
/-- Cell 18 at j = 1516: u = 93347 + 1516*524288 = 794913955, B = 457870438162, arrivals 226/310. -/
theorem cell18_arrivals :
    iter 226 457870438162 = 1 ∧ iter 310 4120833943457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457870438162 ↔ P 4120833943457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 309, value 2. -/
theorem cell18_meet : iter 309 457870438162 = iter 309 4120833943457 := by
  decide +kernel
/-- Cell 28 at j = 1516: u = 409824419 + 1516*452984832 = 687134829731, B = 395789661925138, arrivals 307/239. -/
theorem cell28_arrivals :
    iter 307 395789661925138 = 1 ∧ iter 239 3562106957326241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395789661925138 ↔ P 3562106957326241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 306, value 2. -/
theorem cell28_meet : iter 306 395789661925138 = iter 306 3562106957326241 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1516: [1, 6, 9, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3493522 ≠ iter k 31441697 ∧
    iter k 111828754 ≠ iter k 1006458785 ∧
    iter k 894562066 ≠ iter k 8051058593 ∧
    iter k 1788440338 ≠ iter k 16095963041 ∧
    iter k 3577376530 ≠ iter k 32196388769 ∧
    iter k 114470186770 ≠ iter k 1030231680929 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1516
