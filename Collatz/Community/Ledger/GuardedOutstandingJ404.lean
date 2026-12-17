set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 404.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 404, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 404 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 404.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ404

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










/-- Cell 0 at j = 404: u = 0 + 404*2 = 808, B = 465490, arrivals 119/130. -/
theorem cell0_arrivals :
    iter 119 465490 = 1 ∧ iter 130 4189409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465490 ↔ P 4189409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 465490 ≠ iter k 4189409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 404: u = 1 + 404*4 = 1617, B = 931474, arrivals 93/177. -/
theorem cell1_arrivals :
    iter 93 931474 = 1 ∧ iter 177 8383265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931474 ↔ P 8383265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 931474 = iter 176 8383265 := by
  decide +kernel
/-- Cell 2 at j = 404: u = 7 + 404*8 = 3239, B = 1865746, arrivals 75/105. -/
theorem cell2_arrivals :
    iter 75 1865746 = 1 ∧ iter 105 16791713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1865746 ↔ P 16791713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 1865746 = iter 104 16791713 := by
  decide +kernel
/-- Cell 3 at j = 404: u = 11 + 404*16 = 6475, B = 3729682, arrivals 95/198. -/
theorem cell3_arrivals :
    iter 95 3729682 = 1 ∧ iter 198 33567137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3729682 ↔ P 33567137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3729682 ≠ iter k 33567137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 404: u = 19 + 404*32 = 12947, B = 7457554, arrivals 77/96. -/
theorem cell4_arrivals :
    iter 77 7457554 = 1 ∧ iter 96 67117985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7457554 ↔ P 67117985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7457554 ≠ iter k 67117985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 404: u = 3 + 404*64 = 25859, B = 14894866, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 14894866 = 1 ∧ iter 116 134053793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14894866 ↔ P 134053793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 23618. -/
theorem cell5_meet : iter 41 14894866 = iter 41 134053793 := by
  decide +kernel
/-- Cell 6 at j = 404: u = 99 + 404*128 = 51811, B = 29843218, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 29843218 = 1 ∧ iter 98 268588961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29843218 ↔ P 268588961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 31547. -/
theorem cell6_meet : iter 40 29843218 = iter 40 268588961 := by
  decide +kernel
/-- Cell 7 at j = 404: u = 35 + 404*256 = 103459, B = 59592466, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 59592466 = 1 ∧ iter 126 536332193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59592466 ↔ P 536332193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5965976. -/
theorem cell7_meet : iter 16 59592466 = iter 16 536332193 := by
  decide +kernel
/-- Cell 8 at j = 404: u = 419 + 404*512 = 207267, B = 119385874, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 119385874 = 1 ∧ iter 100 1074472865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119385874 ↔ P 1074472865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 71, value 2531. -/
theorem cell8_meet : iter 71 119385874 = iter 71 1074472865 := by
  decide +kernel
/-- Cell 9 at j = 404: u = 675 + 404*1024 = 414371, B = 238677778, arrivals 158/204. -/
theorem cell9_arrivals :
    iter 158 238677778 = 1 ∧ iter 204 2148100001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238677778 ↔ P 2148100001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 238677778 = iter 203 2148100001 := by
  decide +kernel
/-- Cell 10 at j = 404: u = 163 + 404*2048 = 827555, B = 476671762, arrivals 140/129. -/
theorem cell10_arrivals :
    iter 140 476671762 = 1 ∧ iter 129 4290045857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476671762 ↔ P 4290045857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 476671762 ≠ iter k 4290045857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 404: u = 1187 + 404*4096 = 1655971, B = 953839378, arrivals 114/187. -/
theorem cell11_arrivals :
    iter 114 953839378 = 1 ∧ iter 187 8584554401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953839378 ↔ P 8584554401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 953839378 ≠ iter k 8584554401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 404: u = 7331 + 404*8192 = 3316899, B = 1910533906, arrivals 115/188. -/
theorem cell12_arrivals :
    iter 115 1910533906 = 1 ∧ iter 188 17194805153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1910533906 ↔ P 17194805153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1910533906 ≠ iter k 17194805153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 404: u = 3235 + 404*16384 = 6622371, B = 3814485778, arrivals 189/246. -/
theorem cell13_arrivals :
    iter 189 3814485778 = 1 ∧ iter 246 34330372001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3814485778 ↔ P 34330372001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3814485778 ≠ iter k 34330372001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 404: u = 11427 + 404*32768 = 13249699, B = 7631826706, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 7631826706 = 1 ∧ iter 190 68686440353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7631826706 ↔ P 68686440353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 90, value 54641. -/
theorem cell14_meet : iter 90 7631826706 = iter 90 68686440353 := by
  decide +kernel
/-- Cell 16 at j = 404: u = 27811 + 404*131072 = 52980899, B = 30516997906, arrivals 135/295. -/
theorem cell16_arrivals :
    iter 135 30516997906 = 1 ∧ iter 295 274652981153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30516997906 ↔ P 274652981153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 294, value 2. -/
theorem cell16_meet : iter 294 30516997906 = iter 294 274652981153 := by
  decide +kernel
/-- Cell 17 at j = 404: u = 224419 + 404*262144 = 106130595, B = 61131222802, arrivals 193/174. -/
theorem cell17_arrivals :
    iter 193 61131222802 = 1 ∧ iter 174 550181005217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61131222802 ↔ P 550181005217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 61131222802 ≠ iter k 550181005217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 404: u = 93347 + 404*524288 = 211905699, B = 122057682706, arrivals 75/213. -/
theorem cell18_arrivals :
    iter 75 122057682706 = 1 ∧ iter 213 1098519144353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122057682706 ↔ P 1098519144353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 122057682706 = iter 212 1098519144353 := by
  decide +kernel
/-- Cell 28 at j = 404: u = 409824419 + 404*452984832 = 183415696547, B = 105647441211154, arrivals 275/194. -/
theorem cell28_arrivals :
    iter 275 105647441211154 = 1 ∧ iter 194 950826970900385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105647441211154 ↔ P 950826970900385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 105647441211154 ≠ iter k 950826970900385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 404: [0, 3, 4, 10, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 465490 ≠ iter k 4189409 ∧
    iter k 3729682 ≠ iter k 33567137 ∧
    iter k 7457554 ≠ iter k 67117985 ∧
    iter k 476671762 ≠ iter k 4290045857 ∧
    iter k 953839378 ≠ iter k 8584554401 ∧
    iter k 1910533906 ≠ iter k 17194805153 ∧
    iter k 3814485778 ≠ iter k 34330372001 ∧
    iter k 61131222802 ≠ iter k 550181005217 ∧
    iter k 105647441211154 ≠ iter k 950826970900385 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ404
