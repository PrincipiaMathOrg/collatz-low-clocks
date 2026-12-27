set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2050.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2050, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2050 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2050.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2050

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










/-- Cell 0 at j = 2050: u = 0 + 2050*2 = 4100, B = 2361682, arrivals 145/99. -/
theorem cell0_arrivals :
    iter 145 2361682 = 1 ∧ iter 99 21255137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2361682 ↔ P 21255137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2361682 = iter 144 21255137 := by
  decide +kernel
/-- Cell 1 at j = 2050: u = 1 + 2050*4 = 8201, B = 4723858, arrivals 146/100. -/
theorem cell1_arrivals :
    iter 146 4723858 = 1 ∧ iter 100 42514721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4723858 ↔ P 42514721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4723858 = iter 145 42514721 := by
  decide +kernel
/-- Cell 2 at j = 2050: u = 7 + 2050*8 = 16407, B = 9450514, arrivals 147/90. -/
theorem cell2_arrivals :
    iter 147 9450514 = 1 ∧ iter 90 85054625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9450514 ↔ P 85054625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9450514 ≠ iter k 85054625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2050: u = 11 + 2050*16 = 32811, B = 18899218, arrivals 148/148. -/
theorem cell3_arrivals :
    iter 148 18899218 = 1 ∧ iter 148 170092961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18899218 ↔ P 170092961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 182. -/
theorem cell3_meet : iter 88 18899218 = iter 88 170092961 := by
  decide +kernel
/-- Cell 4 at j = 2050: u = 19 + 2050*32 = 65619, B = 37796626, arrivals 103/176. -/
theorem cell4_arrivals :
    iter 103 37796626 = 1 ∧ iter 176 340169633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37796626 ↔ P 340169633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37796626 ≠ iter k 340169633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2050: u = 3 + 2050*64 = 131203, B = 75573010, arrivals 104/177. -/
theorem cell5_arrivals :
    iter 104 75573010 = 1 ∧ iter 177 680157089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75573010 ↔ P 680157089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75573010 ≠ iter k 680157089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2050: u = 99 + 2050*128 = 262499, B = 151199506, arrivals 197/151. -/
theorem cell6_arrivals :
    iter 197 151199506 = 1 ∧ iter 151 1360795553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151199506 ↔ P 1360795553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 151199506 = iter 196 1360795553 := by
  decide +kernel
/-- Cell 7 at j = 2050: u = 35 + 2050*256 = 524835, B = 302305042, arrivals 122/76. -/
theorem cell7_arrivals :
    iter 122 302305042 = 1 ∧ iter 76 2720745377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302305042 ↔ P 2720745377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 121, value 2. -/
theorem cell7_meet : iter 121 302305042 = iter 121 2720745377 := by
  decide +kernel
/-- Cell 8 at j = 2050: u = 419 + 2050*512 = 1050019, B = 604811026, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 604811026 = 1 ∧ iter 153 5443299233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604811026 ↔ P 5443299233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 163667972. -/
theorem cell8_meet : iter 32 604811026 = iter 32 5443299233 := by
  decide +kernel
/-- Cell 9 at j = 2050: u = 675 + 2050*1024 = 2099875, B = 1209528082, arrivals 176/181. -/
theorem cell9_arrivals :
    iter 176 1209528082 = 1 ∧ iter 181 10885752737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209528082 ↔ P 10885752737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1209528082 ≠ iter k 10885752737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2050: u = 163 + 2050*2048 = 4198563, B = 2418372370, arrivals 182/125. -/
theorem cell10_arrivals :
    iter 182 2418372370 = 1 ∧ iter 125 21765351329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2418372370 ↔ P 21765351329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2418372370 ≠ iter k 21765351329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2050: u = 1187 + 2050*4096 = 8397987, B = 4837240594, arrivals 126/202. -/
theorem cell11_arrivals :
    iter 126 4837240594 = 1 ∧ iter 202 43535165345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4837240594 ↔ P 43535165345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4837240594 = iter 201 43535165345 := by
  decide +kernel
/-- Cell 12 at j = 2050: u = 7331 + 2050*8192 = 16800931, B = 9677336338, arrivals 100/157. -/
theorem cell12_arrivals :
    iter 100 9677336338 = 1 ∧ iter 157 87096027041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9677336338 ↔ P 87096027041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9677336338 ≠ iter k 87096027041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2050: u = 3235 + 2050*16384 = 33590435, B = 19348090642, arrivals 204/101. -/
theorem cell13_arrivals :
    iter 204 19348090642 = 1 ∧ iter 101 174132815777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19348090642 ↔ P 174132815777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19348090642 ≠ iter k 174132815777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2050: u = 11427 + 2050*32768 = 67185827, B = 38699036434, arrivals 129/102. -/
theorem cell14_arrivals :
    iter 129 38699036434 = 1 ∧ iter 102 348291327905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38699036434 ↔ P 348291327905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38699036434 ≠ iter k 348291327905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2050: u = 27811 + 2050*131072 = 268725411, B = 154785836818, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 154785836818 = 1 ∧ iter 188 1393072531361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154785836818 ↔ P 1393072531361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 229830500. -/
theorem cell16_meet : iter 30 154785836818 = iter 30 1393072531361 := by
  decide +kernel
/-- Cell 17 at j = 2050: u = 224419 + 2050*262144 = 537619619, B = 309668900626, arrivals 162/208. -/
theorem cell17_arrivals :
    iter 162 309668900626 = 1 ∧ iter 208 2787020105633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309668900626 ↔ P 2787020105633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 309668900626 = iter 207 2787020105633 := by
  decide +kernel
/-- Cell 18 at j = 2050: u = 93347 + 2050*524288 = 1074883747, B = 619133038354, arrivals 217/217. -/
theorem cell18_arrivals :
    iter 217 619133038354 = 1 ∧ iter 217 5572197345185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619133038354 ↔ P 5572197345185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 196561910. -/
theorem cell18_meet : iter 56 619133038354 = iter 56 5572197345185 := by
  decide +kernel
/-- Cell 28 at j = 2050: u = 409824419 + 2050*452984832 = 929028730019, B = 535120548491026, arrivals 214/298. -/
theorem cell28_arrivals :
    iter 214 535120548491026 = 1 ∧ iter 298 4816084936419233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535120548491026 ↔ P 4816084936419233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 535120548491026 = iter 297 4816084936419233 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2050: [2, 4, 5, 9, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9450514 ≠ iter k 85054625 ∧
    iter k 37796626 ≠ iter k 340169633 ∧
    iter k 75573010 ≠ iter k 680157089 ∧
    iter k 1209528082 ≠ iter k 10885752737 ∧
    iter k 2418372370 ≠ iter k 21765351329 ∧
    iter k 9677336338 ≠ iter k 87096027041 ∧
    iter k 19348090642 ≠ iter k 174132815777 ∧
    iter k 38699036434 ≠ iter k 348291327905 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2050
