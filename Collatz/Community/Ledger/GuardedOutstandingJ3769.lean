set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3769.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3769, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3769 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3769.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3769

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










/-- Cell 0 at j = 3769: u = 0 + 3769*2 = 7538, B = 4341970, arrivals 65/81. -/
theorem cell0_arrivals :
    iter 65 4341970 = 1 ∧ iter 81 39077729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4341970 ↔ P 39077729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 2. -/
theorem cell0_meet : iter 80 4341970 = iter 80 39077729 := by
  decide +kernel
/-- Cell 1 at j = 3769: u = 1 + 3769*4 = 15077, B = 8684434, arrivals 82/139. -/
theorem cell1_arrivals :
    iter 82 8684434 = 1 ∧ iter 139 78159905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8684434 ↔ P 78159905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8684434 ≠ iter k 78159905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3769: u = 7 + 3769*8 = 30159, B = 17371666, arrivals 83/121. -/
theorem cell2_arrivals :
    iter 83 17371666 = 1 ∧ iter 121 156344993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17371666 ↔ P 156344993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 17371666 = iter 120 156344993 := by
  decide +kernel
/-- Cell 3 at j = 3769: u = 11 + 3769*16 = 60315, B = 34741522, arrivals 122/152. -/
theorem cell3_arrivals :
    iter 122 34741522 = 1 ∧ iter 152 312673697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34741522 ↔ P 312673697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 34741522 = iter 151 312673697 := by
  decide +kernel
/-- Cell 4 at j = 3769: u = 19 + 3769*32 = 120627, B = 69481234, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 69481234 = 1 ∧ iter 123 625331105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69481234 ↔ P 625331105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 125633. -/
theorem cell4_meet : iter 63 69481234 = iter 63 625331105 := by
  decide +kernel
/-- Cell 5 at j = 3769: u = 3 + 3769*64 = 241219, B = 138942226, arrivals 151/54. -/
theorem cell5_arrivals :
    iter 151 138942226 = 1 ∧ iter 54 1250480033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138942226 ↔ P 1250480033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138942226 ≠ iter k 1250480033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3769: u = 99 + 3769*128 = 482531, B = 277937938, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 277937938 = 1 ∧ iter 163 2501441441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277937938 ↔ P 2501441441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 31303325. -/
theorem cell6_meet : iter 19 277937938 = iter 19 2501441441 := by
  decide +kernel
/-- Cell 7 at j = 3769: u = 35 + 3769*256 = 964899, B = 555781906, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 555781906 = 1 ∧ iter 126 5002037153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555781906 ↔ P 5002037153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 83461421. -/
theorem cell7_meet : iter 17 555781906 = iter 17 5002037153 := by
  decide +kernel
/-- Cell 8 at j = 3769: u = 419 + 3769*512 = 1930147, B = 1111764754, arrivals 146/127. -/
theorem cell8_arrivals :
    iter 146 1111764754 = 1 ∧ iter 127 10005882785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111764754 ↔ P 10005882785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1111764754 ≠ iter k 10005882785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3769: u = 675 + 3769*1024 = 3860131, B = 2223435538, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2223435538 = 1 ∧ iter 158 20010919841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2223435538 ↔ P 20010919841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 1154. -/
theorem cell9_meet : iter 135 2223435538 = iter 135 20010919841 := by
  decide +kernel
/-- Cell 10 at j = 3769: u = 163 + 3769*2048 = 7719075, B = 4446187282, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4446187282 = 1 ∧ iter 148 40015685537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4446187282 ↔ P 40015685537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 117632. -/
theorem cell10_meet : iter 58 4446187282 = iter 58 40015685537 := by
  decide +kernel
/-- Cell 11 at j = 3769: u = 1187 + 3769*4096 = 15439011, B = 8892870418, arrivals 187/149. -/
theorem cell11_arrivals :
    iter 187 8892870418 = 1 ∧ iter 149 80035833761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8892870418 ↔ P 80035833761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8892870418 = iter 186 80035833761 := by
  decide +kernel
/-- Cell 12 at j = 3769: u = 7331 + 3769*8192 = 30882979, B = 17788595986, arrivals 234/131. -/
theorem cell12_arrivals :
    iter 234 17788595986 = 1 ∧ iter 131 160097363873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17788595986 ↔ P 160097363873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17788595986 ≠ iter k 160097363873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3769: u = 3235 + 3769*16384 = 61754531, B = 35570609938, arrivals 132/189. -/
theorem cell13_arrivals :
    iter 132 35570609938 = 1 ∧ iter 189 320135489441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35570609938 ↔ P 320135489441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35570609938 ≠ iter k 320135489441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3769: u = 11427 + 3769*32768 = 123514019, B = 71144075026, arrivals 228/117. -/
theorem cell14_arrivals :
    iter 228 71144075026 = 1 ∧ iter 117 640296675233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71144075026 ↔ P 640296675233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71144075026 ≠ iter k 640296675233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3769: u = 27811 + 3769*131072 = 494038179, B = 284565991186, arrivals 162/192. -/
theorem cell16_arrivals :
    iter 162 284565991186 = 1 ∧ iter 192 2561093920673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284565991186 ↔ P 2561093920673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 284565991186 = iter 191 2561093920673 := by
  decide +kernel
/-- Cell 17 at j = 3769: u = 224419 + 3769*262144 = 988245155, B = 569229209362, arrivals 136/185. -/
theorem cell17_arrivals :
    iter 136 569229209362 = 1 ∧ iter 185 5123062884257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569229209362 ↔ P 5123062884257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 569229209362 ≠ iter k 5123062884257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3769: u = 93347 + 3769*524288 = 1976134819, B = 1138253655826, arrivals 156/202. -/
theorem cell18_arrivals :
    iter 156 1138253655826 = 1 ∧ iter 202 10244282902433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138253655826 ↔ P 10244282902433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1138253655826 = iter 201 10244282902433 := by
  decide +kernel
/-- Cell 28 at j = 3769: u = 409824419 + 3769*452984832 = 1707709656227, B = 983640761986834, arrivals 191/188. -/
theorem cell28_arrivals :
    iter 191 983640761986834 = 1 ∧ iter 188 8852766857881505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983640761986834 ↔ P 8852766857881505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 983640761986834 ≠ iter k 8852766857881505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3769: [1, 5, 8, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8684434 ≠ iter k 78159905 ∧
    iter k 138942226 ≠ iter k 1250480033 ∧
    iter k 1111764754 ≠ iter k 10005882785 ∧
    iter k 17788595986 ≠ iter k 160097363873 ∧
    iter k 35570609938 ≠ iter k 320135489441 ∧
    iter k 71144075026 ≠ iter k 640296675233 ∧
    iter k 569229209362 ≠ iter k 5123062884257 ∧
    iter k 983640761986834 ≠ iter k 8852766857881505 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3769
