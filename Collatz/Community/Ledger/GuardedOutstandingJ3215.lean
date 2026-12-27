set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3215.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3215, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3215 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3215.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3215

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










/-- Cell 0 at j = 3215: u = 0 + 3215*2 = 6430, B = 3703762, arrivals 76/106. -/
theorem cell0_arrivals :
    iter 76 3703762 = 1 ∧ iter 106 33333857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3703762 ↔ P 33333857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3703762 = iter 105 33333857 := by
  decide +kernel
/-- Cell 1 at j = 3215: u = 1 + 3215*4 = 12861, B = 7408018, arrivals 61/110. -/
theorem cell1_arrivals :
    iter 61 7408018 = 1 ∧ iter 110 66672161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7408018 ↔ P 66672161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7408018 ≠ iter k 66672161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3215: u = 7 + 3215*8 = 25727, B = 14818834, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 14818834 = 1 ∧ iter 81 133369505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14818834 ↔ P 133369505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 250634. -/
theorem cell2_meet : iter 36 14818834 = iter 36 133369505 := by
  decide +kernel
/-- Cell 3 at j = 3215: u = 11 + 3215*16 = 51451, B = 29635858, arrivals 79/98. -/
theorem cell3_arrivals :
    iter 79 29635858 = 1 ∧ iter 98 266722721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29635858 ↔ P 266722721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29635858 ≠ iter k 266722721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3215: u = 19 + 3215*32 = 102899, B = 59269906, arrivals 175/156. -/
theorem cell4_arrivals :
    iter 175 59269906 = 1 ∧ iter 156 533429153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59269906 ↔ P 533429153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59269906 ≠ iter k 533429153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3215: u = 3 + 3215*64 = 205763, B = 118519570, arrivals 130/146. -/
theorem cell5_arrivals :
    iter 130 118519570 = 1 ∧ iter 146 1066676129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118519570 ↔ P 1066676129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 118519570 = iter 145 1066676129 := by
  decide +kernel
/-- Cell 6 at j = 3215: u = 99 + 3215*128 = 411619, B = 237092626, arrivals 177/85. -/
theorem cell6_arrivals :
    iter 177 237092626 = 1 ∧ iter 85 2133833633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237092626 ↔ P 2133833633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 237092626 = iter 176 2133833633 := by
  decide +kernel
/-- Cell 7 at j = 3215: u = 35 + 3215*256 = 823075, B = 474091282, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 474091282 = 1 ∧ iter 113 4266821537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474091282 ↔ P 4266821537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 106790987. -/
theorem cell7_meet : iter 18 474091282 = iter 18 4266821537 := by
  decide +kernel
/-- Cell 8 at j = 3215: u = 419 + 3215*512 = 1646499, B = 948383506, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 948383506 = 1 ∧ iter 141 8535451553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948383506 ↔ P 8535451553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 22530998. -/
theorem cell8_meet : iter 26 948383506 = iter 26 8535451553 := by
  decide +kernel
/-- Cell 9 at j = 3215: u = 675 + 3215*1024 = 3292835, B = 1896673042, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1896673042 = 1 ∧ iter 104 17070057377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1896673042 ↔ P 17070057377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 25346117. -/
theorem cell9_meet : iter 30 1896673042 = iter 30 17070057377 := by
  decide +kernel
/-- Cell 10 at j = 3215: u = 163 + 3215*2048 = 6584483, B = 3792662290, arrivals 86/189. -/
theorem cell10_arrivals :
    iter 86 3792662290 = 1 ∧ iter 189 34133960609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3792662290 ↔ P 34133960609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3792662290 ≠ iter k 34133960609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3215: u = 1187 + 3215*4096 = 13169827, B = 7585820434, arrivals 117/106. -/
theorem cell11_arrivals :
    iter 117 7585820434 = 1 ∧ iter 106 68272383905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7585820434 ↔ P 68272383905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7585820434 ≠ iter k 68272383905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3215: u = 7331 + 3215*8192 = 26344611, B = 15174496018, arrivals 91/267. -/
theorem cell12_arrivals :
    iter 91 15174496018 = 1 ∧ iter 267 136570464161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15174496018 ↔ P 136570464161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 15174496018 = iter 266 136570464161 := by
  decide +kernel
/-- Cell 13 at j = 3215: u = 3235 + 3215*16384 = 52677795, B = 30342410002, arrivals 154/192. -/
theorem cell13_arrivals :
    iter 154 30342410002 = 1 ∧ iter 192 273081690017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30342410002 ↔ P 273081690017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 30342410002 = iter 191 273081690017 := by
  decide +kernel
/-- Cell 14 at j = 3215: u = 11427 + 3215*32768 = 105360547, B = 60687675154, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 60687675154 = 1 ∧ iter 123 546189076385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60687675154 ↔ P 546189076385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 5708765. -/
theorem cell14_meet : iter 53 60687675154 = iter 53 546189076385 := by
  decide +kernel
/-- Cell 16 at j = 3215: u = 27811 + 3215*131072 = 421424291, B = 242740391698, arrivals 214/298. -/
theorem cell16_arrivals :
    iter 214 242740391698 = 1 ∧ iter 298 2184663525281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242740391698 ↔ P 2184663525281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 297, value 2. -/
theorem cell16_meet : iter 297 242740391698 = iter 297 2184663525281 := by
  decide +kernel
/-- Cell 17 at j = 3215: u = 224419 + 3215*262144 = 843017379, B = 485578010386, arrivals 126/196. -/
theorem cell17_arrivals :
    iter 126 485578010386 = 1 ∧ iter 196 4370202093473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485578010386 ↔ P 4370202093473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 485578010386 = iter 195 4370202093473 := by
  decide +kernel
/-- Cell 18 at j = 3215: u = 93347 + 3215*524288 = 1685679267, B = 970951257874, arrivals 143/224. -/
theorem cell18_arrivals :
    iter 143 970951257874 = 1 ∧ iter 224 8738561320865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970951257874 ↔ P 8738561320865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 970951257874 ≠ iter k 8738561320865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3215: u = 409824419 + 3215*452984832 = 1456756059299, B = 839091490156306, arrivals 202/362. -/
theorem cell28_arrivals :
    iter 202 839091490156306 = 1 ∧ iter 362 7551823411406753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839091490156306 ↔ P 7551823411406753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 361, value 2. -/
theorem cell28_meet : iter 361 839091490156306 = iter 361 7551823411406753 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3215: [1, 3, 4, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7408018 ≠ iter k 66672161 ∧
    iter k 29635858 ≠ iter k 266722721 ∧
    iter k 59269906 ≠ iter k 533429153 ∧
    iter k 3792662290 ≠ iter k 34133960609 ∧
    iter k 7585820434 ≠ iter k 68272383905 ∧
    iter k 970951257874 ≠ iter k 8738561320865 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3215
