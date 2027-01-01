set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3800.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3800, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3800 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3800.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3800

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










/-- Cell 0 at j = 3800: u = 0 + 3800*2 = 7600, B = 4377682, arrivals 130/114. -/
theorem cell0_arrivals :
    iter 130 4377682 = 1 ∧ iter 114 39399137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4377682 ↔ P 39399137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4377682 = iter 129 39399137 := by
  decide +kernel
/-- Cell 1 at j = 3800: u = 1 + 3800*4 = 15201, B = 8755858, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8755858 = 1 ∧ iter 139 78802721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8755858 ↔ P 78802721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 888536. -/
theorem cell1_meet : iter 35 8755858 = iter 35 78802721 := by
  decide +kernel
/-- Cell 2 at j = 3800: u = 7 + 3800*8 = 30407, B = 17514514, arrivals 113/159. -/
theorem cell2_arrivals :
    iter 113 17514514 = 1 ∧ iter 159 157630625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17514514 ↔ P 157630625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17514514 = iter 158 157630625 := by
  decide +kernel
/-- Cell 3 at j = 3800: u = 11 + 3800*16 = 60811, B = 35027218, arrivals 206/114. -/
theorem cell3_arrivals :
    iter 206 35027218 = 1 ∧ iter 114 315244961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35027218 ↔ P 315244961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 35027218 = iter 205 315244961 := by
  decide +kernel
/-- Cell 4 at j = 3800: u = 19 + 3800*32 = 121619, B = 70052626, arrivals 115/134. -/
theorem cell4_arrivals :
    iter 115 70052626 = 1 ∧ iter 134 630473633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70052626 ↔ P 630473633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70052626 ≠ iter k 630473633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3800: u = 3 + 3800*64 = 243203, B = 140085010, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 140085010 = 1 ∧ iter 162 1260765089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140085010 ↔ P 1260765089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 4212047. -/
theorem cell5_meet : iter 32 140085010 = iter 32 1260765089 := by
  decide +kernel
/-- Cell 6 at j = 3800: u = 99 + 3800*128 = 486499, B = 280223506, arrivals 209/209. -/
theorem cell6_arrivals :
    iter 209 280223506 = 1 ∧ iter 209 2522011553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280223506 ↔ P 2522011553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 8876459. -/
theorem cell6_meet : iter 24 280223506 = iter 24 2522011553 := by
  decide +kernel
/-- Cell 7 at j = 3800: u = 35 + 3800*256 = 972835, B = 560353042, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 560353042 = 1 ∧ iter 164 5043177377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560353042 ↔ P 5043177377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56098577. -/
theorem cell7_meet : iter 16 560353042 = iter 16 5043177377 := by
  decide +kernel
/-- Cell 8 at j = 3800: u = 419 + 3800*512 = 1946019, B = 1120907026, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1120907026 = 1 ∧ iter 192 10088163233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120907026 ↔ P 10088163233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 84162953. -/
theorem cell8_meet : iter 18 1120907026 = iter 18 10088163233 := by
  decide +kernel
/-- Cell 9 at j = 3800: u = 675 + 3800*1024 = 3891875, B = 2241720082, arrivals 139/223. -/
theorem cell9_arrivals :
    iter 139 2241720082 = 1 ∧ iter 223 20175480737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2241720082 ↔ P 20175480737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 2241720082 = iter 222 20175480737 := by
  decide +kernel
/-- Cell 10 at j = 3800: u = 163 + 3800*2048 = 7782563, B = 4482756370, arrivals 156/232. -/
theorem cell10_arrivals :
    iter 156 4482756370 = 1 ∧ iter 232 40344807329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4482756370 ↔ P 40344807329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4482756370 = iter 231 40344807329 := by
  decide +kernel
/-- Cell 11 at j = 3800: u = 1187 + 3800*4096 = 15565987, B = 8966008594, arrivals 233/125. -/
theorem cell11_arrivals :
    iter 233 8966008594 = 1 ∧ iter 125 80694077345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8966008594 ↔ P 80694077345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 8966008594 = iter 232 80694077345 := by
  decide +kernel
/-- Cell 12 at j = 3800: u = 7331 + 3800*8192 = 31136931, B = 17934872338, arrivals 150/126. -/
theorem cell12_arrivals :
    iter 150 17934872338 = 1 ∧ iter 126 161413851041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17934872338 ↔ P 161413851041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17934872338 = iter 149 161413851041 := by
  decide +kernel
/-- Cell 13 at j = 3800: u = 3235 + 3800*16384 = 62262435, B = 35863162642, arrivals 127/235. -/
theorem cell13_arrivals :
    iter 127 35863162642 = 1 ∧ iter 235 322768463777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35863162642 ↔ P 322768463777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 35863162642 = iter 234 322768463777 := by
  decide +kernel
/-- Cell 14 at j = 3800: u = 11427 + 3800*32768 = 124529827, B = 71729180434, arrivals 128/144. -/
theorem cell14_arrivals :
    iter 128 71729180434 = 1 ∧ iter 144 645562623905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71729180434 ↔ P 645562623905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 71729180434 = iter 143 645562623905 := by
  decide +kernel
/-- Cell 16 at j = 3800: u = 27811 + 3800*131072 = 498101411, B = 286906412818, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 286906412818 = 1 ∧ iter 192 2582157715361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286906412818 ↔ P 2582157715361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 63973199. -/
theorem cell16_meet : iter 47 286906412818 = iter 47 2582157715361 := by
  decide +kernel
/-- Cell 17 at j = 3800: u = 224419 + 3800*262144 = 996371619, B = 573910052626, arrivals 147/215. -/
theorem cell17_arrivals :
    iter 147 573910052626 = 1 ∧ iter 215 5165190473633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573910052626 ↔ P 5165190473633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 573910052626 = iter 214 5165190473633 := by
  decide +kernel
/-- Cell 18 at j = 3800: u = 93347 + 3800*524288 = 1992387747, B = 1147615342354, arrivals 156/164. -/
theorem cell18_arrivals :
    iter 156 1147615342354 = 1 ∧ iter 164 10328538081185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147615342354 ↔ P 10328538081185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1147615342354 = iter 163 10328538081185 := by
  decide +kernel
/-- Cell 28 at j = 3800: u = 409824419 + 3800*452984832 = 1721752186019, B = 991729259147026, arrivals 137/137. -/
theorem cell28_arrivals :
    iter 137 991729259147026 = 1 ∧ iter 137 8925563332323233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991729259147026 ↔ P 8925563332323233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 524163944468. -/
theorem cell28_meet : iter 41 991729259147026 = iter 41 8925563332323233 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 3800: [4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70052626 ≠ iter k 630473633 :=
  cell4_never_meet k

end GuardedOutstandingJ3800
