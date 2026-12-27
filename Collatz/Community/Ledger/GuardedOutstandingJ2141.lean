set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2141.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2141, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2141 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2141.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2141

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










/-- Cell 0 at j = 2141: u = 0 + 2141*2 = 4282, B = 2466514, arrivals 77/96. -/
theorem cell0_arrivals :
    iter 77 2466514 = 1 ∧ iter 96 22198625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2466514 ↔ P 22198625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2466514 ≠ iter k 22198625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2141: u = 1 + 2141*4 = 8565, B = 4933522, arrivals 78/162. -/
theorem cell1_arrivals :
    iter 78 4933522 = 1 ∧ iter 162 44401697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4933522 ↔ P 44401697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 4933522 = iter 161 44401697 := by
  decide +kernel
/-- Cell 2 at j = 2141: u = 7 + 2141*8 = 17135, B = 9869842, arrivals 98/98. -/
theorem cell2_arrivals :
    iter 98 9869842 = 1 ∧ iter 98 88828577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9869842 ↔ P 88828577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 11. -/
theorem cell2_meet : iter 88 9869842 = iter 88 88828577 := by
  decide +kernel
/-- Cell 3 at j = 2141: u = 11 + 2141*16 = 34267, B = 19737874, arrivals 137/113. -/
theorem cell3_arrivals :
    iter 137 19737874 = 1 ∧ iter 113 177640865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19737874 ↔ P 177640865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 19737874 = iter 136 177640865 := by
  decide +kernel
/-- Cell 4 at j = 2141: u = 19 + 2141*32 = 68531, B = 39473938, arrivals 100/222. -/
theorem cell4_arrivals :
    iter 100 39473938 = 1 ∧ iter 222 355265441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39473938 ↔ P 355265441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 221, value 2. -/
theorem cell4_meet : iter 221 39473938 = iter 221 355265441 := by
  decide +kernel
/-- Cell 5 at j = 2141: u = 3 + 2141*64 = 137027, B = 78927634, arrivals 212/212. -/
theorem cell5_arrivals :
    iter 212 78927634 = 1 ∧ iter 212 710348705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78927634 ↔ P 710348705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 1069139. -/
theorem cell5_meet : iter 49 78927634 = iter 49 710348705 := by
  decide +kernel
/-- Cell 6 at j = 2141: u = 99 + 2141*128 = 274147, B = 157908754, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 157908754 = 1 ∧ iter 132 1421178785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157908754 ↔ P 1421178785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 160607. -/
theorem cell6_meet : iter 67 157908754 = iter 67 1421178785 := by
  decide +kernel
/-- Cell 7 at j = 2141: u = 35 + 2141*256 = 548131, B = 315723538, arrivals 103/114. -/
theorem cell7_arrivals :
    iter 103 315723538 = 1 ∧ iter 114 2841511841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315723538 ↔ P 2841511841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 315723538 ≠ iter k 2841511841 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2141: u = 419 + 2141*512 = 1096611, B = 631648018, arrivals 104/142. -/
theorem cell8_arrivals :
    iter 104 631648018 = 1 ∧ iter 142 5684832161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631648018 ↔ P 5684832161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 631648018 = iter 141 5684832161 := by
  decide +kernel
/-- Cell 9 at j = 2141: u = 675 + 2141*1024 = 2193059, B = 1263202066, arrivals 105/311. -/
theorem cell9_arrivals :
    iter 105 1263202066 = 1 ∧ iter 311 11368818593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263202066 ↔ P 11368818593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 310, value 2. -/
theorem cell9_meet : iter 310 1263202066 = iter 310 11368818593 := by
  decide +kernel
/-- Cell 10 at j = 2141: u = 163 + 2141*2048 = 4384931, B = 2525720338, arrivals 106/209. -/
theorem cell10_arrivals :
    iter 106 2525720338 = 1 ∧ iter 209 22731483041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2525720338 ↔ P 22731483041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2525720338 ≠ iter k 22731483041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2141: u = 1187 + 2141*4096 = 8770723, B = 5051936530, arrivals 237/164. -/
theorem cell11_arrivals :
    iter 237 5051936530 = 1 ∧ iter 164 45467428769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5051936530 ↔ P 45467428769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5051936530 ≠ iter k 45467428769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2141: u = 7331 + 2141*8192 = 17546403, B = 10106728210, arrivals 176/257. -/
theorem cell12_arrivals :
    iter 176 10106728210 = 1 ∧ iter 257 90960553889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10106728210 ↔ P 90960553889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10106728210 ≠ iter k 90960553889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2141: u = 3235 + 2141*16384 = 35081379, B = 20206874386, arrivals 174/109. -/
theorem cell13_arrivals :
    iter 174 20206874386 = 1 ∧ iter 109 181861869473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20206874386 ↔ P 181861869473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20206874386 ≠ iter k 181861869473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2141: u = 11427 + 2141*32768 = 70167715, B = 40416603922, arrivals 232/167. -/
theorem cell14_arrivals :
    iter 232 40416603922 = 1 ∧ iter 167 363749435297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40416603922 ↔ P 363749435297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40416603922 ≠ iter k 363749435297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2141: u = 27811 + 2141*131072 = 280652963, B = 161656106770, arrivals 115/150. -/
theorem cell16_arrivals :
    iter 115 161656106770 = 1 ∧ iter 150 1454904960929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161656106770 ↔ P 1454904960929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 161656106770 ≠ iter k 1454904960929 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2141: u = 224419 + 2141*262144 = 561474723, B = 323409440530, arrivals 143/254. -/
theorem cell17_arrivals :
    iter 143 323409440530 = 1 ∧ iter 254 2910684964769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323409440530 ↔ P 2910684964769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 323409440530 ≠ iter k 2910684964769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2141: u = 93347 + 2141*524288 = 1122593955, B = 646614118162, arrivals 152/244. -/
theorem cell18_arrivals :
    iter 152 646614118162 = 1 ∧ iter 244 5819527063457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646614118162 ↔ P 5819527063457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 646614118162 = iter 243 5819527063457 := by
  decide +kernel
/-- Cell 28 at j = 2141: u = 409824419 + 2141*452984832 = 970250349731, B = 558864201445138, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 558864201445138 = 1 ∧ iter 203 5029777813006241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558864201445138 ↔ P 5029777813006241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 5263056065. -/
theorem cell28_meet : iter 69 558864201445138 = iter 69 5029777813006241 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2141: [0, 7, 10, 11, 12, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2466514 ≠ iter k 22198625 ∧
    iter k 315723538 ≠ iter k 2841511841 ∧
    iter k 2525720338 ≠ iter k 22731483041 ∧
    iter k 5051936530 ≠ iter k 45467428769 ∧
    iter k 10106728210 ≠ iter k 90960553889 ∧
    iter k 20206874386 ≠ iter k 181861869473 ∧
    iter k 40416603922 ≠ iter k 363749435297 ∧
    iter k 161656106770 ≠ iter k 1454904960929 ∧
    iter k 323409440530 ≠ iter k 2910684964769 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2141
