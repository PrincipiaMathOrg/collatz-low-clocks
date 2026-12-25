set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1475.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1475, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1475 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1475.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1475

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










/-- Cell 0 at j = 1475: u = 0 + 1475*2 = 2950, B = 1699282, arrivals 116/86. -/
theorem cell0_arrivals :
    iter 116 1699282 = 1 ∧ iter 86 15293537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1699282 ↔ P 15293537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1699282 = iter 115 15293537 := by
  decide +kernel
/-- Cell 1 at j = 1475: u = 1 + 1475*4 = 5901, B = 3399058, arrivals 117/109. -/
theorem cell1_arrivals :
    iter 117 3399058 = 1 ∧ iter 109 30591521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3399058 ↔ P 30591521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 3399058 = iter 116 30591521 := by
  decide +kernel
/-- Cell 2 at j = 1475: u = 7 + 1475*8 = 11807, B = 6800914, arrivals 99/137. -/
theorem cell2_arrivals :
    iter 99 6800914 = 1 ∧ iter 137 61208225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6800914 ↔ P 61208225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6800914 = iter 136 61208225 := by
  decide +kernel
/-- Cell 3 at j = 1475: u = 11 + 1475*16 = 23611, B = 13600018, arrivals 249/203. -/
theorem cell3_arrivals :
    iter 249 13600018 = 1 ∧ iter 203 122400161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13600018 ↔ P 122400161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 248, value 2. -/
theorem cell3_meet : iter 248 13600018 = iter 248 122400161 := by
  decide +kernel
/-- Cell 4 at j = 1475: u = 19 + 1475*32 = 47219, B = 27198226, arrivals 139/128. -/
theorem cell4_arrivals :
    iter 139 27198226 = 1 ∧ iter 128 244784033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27198226 ↔ P 244784033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27198226 ≠ iter k 244784033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1475: u = 3 + 1475*64 = 94403, B = 54376210, arrivals 67/67. -/
theorem cell5_arrivals :
    iter 67 54376210 = 1 ∧ iter 67 489385889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54376210 ↔ P 489385889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 322958. -/
theorem cell5_meet : iter 28 54376210 = iter 28 489385889 := by
  decide +kernel
/-- Cell 6 at j = 1475: u = 99 + 1475*128 = 188899, B = 108805906, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 108805906 = 1 ∧ iter 130 979253153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108805906 ↔ P 979253153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 209. -/
theorem cell6_meet : iter 103 108805906 = iter 103 979253153 := by
  decide +kernel
/-- Cell 7 at j = 1475: u = 35 + 1475*256 = 377635, B = 217517842, arrivals 253/93. -/
theorem cell7_arrivals :
    iter 253 217517842 = 1 ∧ iter 93 1957660577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217517842 ↔ P 1957660577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 252, value 2. -/
theorem cell7_meet : iter 252 217517842 = iter 252 1957660577 := by
  decide +kernel
/-- Cell 8 at j = 1475: u = 419 + 1475*512 = 755619, B = 435236626, arrivals 132/143. -/
theorem cell8_arrivals :
    iter 132 435236626 = 1 ∧ iter 143 3917129633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435236626 ↔ P 3917129633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 435236626 ≠ iter k 3917129633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1475: u = 675 + 1475*1024 = 1511075, B = 870379282, arrivals 209/106. -/
theorem cell9_arrivals :
    iter 209 870379282 = 1 ∧ iter 106 7833413537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870379282 ↔ P 7833413537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 870379282 ≠ iter k 7833413537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1475: u = 163 + 1475*2048 = 3020963, B = 1740074770, arrivals 153/210. -/
theorem cell10_arrivals :
    iter 153 1740074770 = 1 ∧ iter 210 15660672929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1740074770 ↔ P 15660672929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1740074770 ≠ iter k 15660672929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1475: u = 1187 + 1475*4096 = 6042787, B = 3480645394, arrivals 146/192. -/
theorem cell11_arrivals :
    iter 146 3480645394 = 1 ∧ iter 192 31325808545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3480645394 ↔ P 31325808545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 191, value 2. -/
theorem cell11_meet : iter 191 3480645394 = iter 191 31325808545 := by
  decide +kernel
/-- Cell 12 at j = 1475: u = 7331 + 1475*8192 = 12090531, B = 6964145938, arrivals 74/136. -/
theorem cell12_arrivals :
    iter 74 6964145938 = 1 ∧ iter 136 62677313441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6964145938 ↔ P 62677313441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 135, value 2. -/
theorem cell12_meet : iter 135 6964145938 = iter 135 62677313441 := by
  decide +kernel
/-- Cell 13 at j = 1475: u = 3235 + 1475*16384 = 24169635, B = 13921709842, arrivals 194/194. -/
theorem cell13_arrivals :
    iter 194 13921709842 = 1 ∧ iter 194 125295388577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13921709842 ↔ P 125295388577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 62860151. -/
theorem cell13_meet : iter 49 13921709842 = iter 49 125295388577 := by
  decide +kernel
/-- Cell 14 at j = 1475: u = 11427 + 1475*32768 = 48344227, B = 27846274834, arrivals 260/214. -/
theorem cell14_arrivals :
    iter 260 27846274834 = 1 ∧ iter 214 250616473505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27846274834 ↔ P 250616473505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 259, value 2. -/
theorem cell14_meet : iter 259 27846274834 = iter 259 250616473505 := by
  decide +kernel
/-- Cell 16 at j = 1475: u = 27811 + 1475*131072 = 193359011, B = 111374790418, arrivals 262/105. -/
theorem cell16_arrivals :
    iter 262 111374790418 = 1 ∧ iter 105 1002373113761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111374790418 ↔ P 1002373113761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 111374790418 ≠ iter k 1002373113761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1475: u = 224419 + 1475*262144 = 386886819, B = 222846807826, arrivals 133/190. -/
theorem cell17_arrivals :
    iter 133 222846807826 = 1 ∧ iter 190 2005621270433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222846807826 ↔ P 2005621270433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 222846807826 ≠ iter k 2005621270433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1475: u = 93347 + 1475*524288 = 773418147, B = 445488852754, arrivals 161/161. -/
theorem cell18_arrivals :
    iter 161 445488852754 = 1 ∧ iter 161 4009399674785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445488852754 ↔ P 4009399674785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 1473266. -/
theorem cell18_meet : iter 61 445488852754 = iter 61 4009399674785 := by
  decide +kernel
/-- Cell 28 at j = 1475: u = 409824419 + 1475*452984832 = 668562451619, B = 385091972132626, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 385091972132626 = 1 ∧ iter 196 3465827749193633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385091972132626 ↔ P 3465827749193633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 146, value 32420. -/
theorem cell28_meet : iter 146 385091972132626 = iter 146 3465827749193633 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1475: [4, 8, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27198226 ≠ iter k 244784033 ∧
    iter k 435236626 ≠ iter k 3917129633 ∧
    iter k 870379282 ≠ iter k 7833413537 ∧
    iter k 1740074770 ≠ iter k 15660672929 ∧
    iter k 111374790418 ≠ iter k 1002373113761 ∧
    iter k 222846807826 ≠ iter k 2005621270433 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1475
