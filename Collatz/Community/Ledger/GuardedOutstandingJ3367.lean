set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3367.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3367, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3367 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3367.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3367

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










/-- Cell 0 at j = 3367: u = 0 + 3367*2 = 6734, B = 3878866, arrivals 206/187. -/
theorem cell0_arrivals :
    iter 206 3878866 = 1 ∧ iter 187 34909793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3878866 ↔ P 34909793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3878866 ≠ iter k 34909793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3367: u = 1 + 3367*4 = 13469, B = 7758226, arrivals 207/104. -/
theorem cell1_arrivals :
    iter 207 7758226 = 1 ∧ iter 104 69824033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7758226 ↔ P 69824033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7758226 ≠ iter k 69824033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3367: u = 7 + 3367*8 = 26943, B = 15519250, arrivals 181/181. -/
theorem cell2_arrivals :
    iter 181 15519250 = 1 ∧ iter 181 139673249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15519250 ↔ P 139673249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 1334. -/
theorem cell2_meet : iter 88 15519250 = iter 88 139673249 := by
  decide +kernel
/-- Cell 3 at j = 3367: u = 11 + 3367*16 = 53883, B = 31036690, arrivals 144/71. -/
theorem cell3_arrivals :
    iter 144 31036690 = 1 ∧ iter 71 279330209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31036690 ↔ P 279330209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31036690 ≠ iter k 279330209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3367: u = 19 + 3367*32 = 107763, B = 62071570, arrivals 72/156. -/
theorem cell4_arrivals :
    iter 72 62071570 = 1 ∧ iter 156 558644129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62071570 ↔ P 558644129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 62071570 = iter 155 558644129 := by
  decide +kernel
/-- Cell 5 at j = 3367: u = 3 + 3367*64 = 215491, B = 124122898, arrivals 184/154. -/
theorem cell5_arrivals :
    iter 184 124122898 = 1 ∧ iter 154 1117106081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124122898 ↔ P 1117106081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 124122898 = iter 183 1117106081 := by
  decide +kernel
/-- Cell 6 at j = 3367: u = 99 + 3367*128 = 431075, B = 248299282, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 248299282 = 1 ∧ iter 185 2234693537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248299282 ↔ P 2234693537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 182. -/
theorem cell6_meet : iter 125 248299282 = iter 125 2234693537 := by
  decide +kernel
/-- Cell 7 at j = 3367: u = 35 + 3367*256 = 861987, B = 496504594, arrivals 129/194. -/
theorem cell7_arrivals :
    iter 129 496504594 = 1 ∧ iter 194 4468541345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496504594 ↔ P 4468541345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 496504594 ≠ iter k 4468541345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3367: u = 419 + 3367*512 = 1724323, B = 993210130, arrivals 157/195. -/
theorem cell8_arrivals :
    iter 157 993210130 = 1 ∧ iter 195 8938891169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993210130 ↔ P 8938891169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 993210130 = iter 194 8938891169 := by
  decide +kernel
/-- Cell 9 at j = 3367: u = 675 + 3367*1024 = 3448483, B = 1986326290, arrivals 188/161. -/
theorem cell9_arrivals :
    iter 188 1986326290 = 1 ∧ iter 161 17876936609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1986326290 ↔ P 17876936609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1986326290 ≠ iter k 17876936609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3367: u = 163 + 3367*2048 = 6895779, B = 3971968786, arrivals 151/143. -/
theorem cell10_arrivals :
    iter 151 3971968786 = 1 ∧ iter 143 35747719073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3971968786 ↔ P 35747719073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3971968786 = iter 150 35747719073 := by
  decide +kernel
/-- Cell 11 at j = 3367: u = 1187 + 3367*4096 = 13792419, B = 7944433426, arrivals 198/190. -/
theorem cell11_arrivals :
    iter 198 7944433426 = 1 ∧ iter 190 71499900833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7944433426 ↔ P 71499900833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 7944433426 = iter 197 71499900833 := by
  decide +kernel
/-- Cell 12 at j = 3367: u = 7331 + 3367*8192 = 27589795, B = 15891722002, arrivals 80/172. -/
theorem cell12_arrivals :
    iter 80 15891722002 = 1 ∧ iter 172 143025498017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15891722002 ↔ P 143025498017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15891722002 = iter 171 143025498017 := by
  decide +kernel
/-- Cell 13 at j = 3367: u = 3235 + 3367*16384 = 55168163, B = 31776861970, arrivals 116/192. -/
theorem cell13_arrivals :
    iter 116 31776861970 = 1 ∧ iter 192 285991757729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31776861970 ↔ P 285991757729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 31776861970 = iter 191 285991757729 := by
  decide +kernel
/-- Cell 14 at j = 3367: u = 11427 + 3367*32768 = 110341283, B = 63556579090, arrivals 258/239. -/
theorem cell14_arrivals :
    iter 258 63556579090 = 1 ∧ iter 239 572009211809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63556579090 ↔ P 572009211809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63556579090 ≠ iter k 572009211809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3367: u = 27811 + 3367*131072 = 441347235, B = 254216007442, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 254216007442 = 1 ∧ iter 222 2287944066977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254216007442 ↔ P 2287944066977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 377467301. -/
theorem cell16_meet : iter 30 254216007442 = iter 30 2287944066977 := by
  decide +kernel
/-- Cell 17 at j = 3367: u = 224419 + 3367*262144 = 882863267, B = 508529241874, arrivals 223/223. -/
theorem cell17_arrivals :
    iter 223 508529241874 = 1 ∧ iter 223 4576763176865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508529241874 ↔ P 4576763176865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 99, value 1727948. -/
theorem cell17_meet : iter 99 508529241874 = iter 99 4576763176865 := by
  decide +kernel
/-- Cell 18 at j = 3367: u = 93347 + 3367*524288 = 1765371043, B = 1016853720850, arrivals 159/224. -/
theorem cell18_arrivals :
    iter 159 1016853720850 = 1 ∧ iter 224 9151683487649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016853720850 ↔ P 9151683487649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1016853720850 ≠ iter k 9151683487649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3367: u = 409824419 + 3367*452984832 = 1525609753763, B = 878751218167570, arrivals 202/267. -/
theorem cell28_arrivals :
    iter 202 878751218167570 = 1 ∧ iter 267 7908760963508129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878751218167570 ↔ P 7908760963508129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 878751218167570 ≠ iter k 7908760963508129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3367: [0, 1, 3, 7, 9, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3878866 ≠ iter k 34909793 ∧
    iter k 7758226 ≠ iter k 69824033 ∧
    iter k 31036690 ≠ iter k 279330209 ∧
    iter k 496504594 ≠ iter k 4468541345 ∧
    iter k 1986326290 ≠ iter k 17876936609 ∧
    iter k 63556579090 ≠ iter k 572009211809 ∧
    iter k 1016853720850 ≠ iter k 9151683487649 ∧
    iter k 878751218167570 ≠ iter k 7908760963508129 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3367
