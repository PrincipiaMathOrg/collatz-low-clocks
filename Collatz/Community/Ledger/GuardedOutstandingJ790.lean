set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 790.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 790, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 790 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 790.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ790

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










/-- Cell 0 at j = 790: u = 0 + 790*2 = 1580, B = 910162, arrivals 126/169. -/
theorem cell0_arrivals :
    iter 126 910162 = 1 ∧ iter 169 8191457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910162 ↔ P 8191457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 910162 ≠ iter k 8191457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 790: u = 1 + 790*4 = 3161, B = 1820818, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 1820818 = 1 ∧ iter 105 16387361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1820818 ↔ P 16387361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 182288. -/
theorem cell1_meet : iter 16 1820818 = iter 16 16387361 := by
  decide +kernel
/-- Cell 2 at j = 790: u = 7 + 790*8 = 6327, B = 3644434, arrivals 76/217. -/
theorem cell2_arrivals :
    iter 76 3644434 = 1 ∧ iter 217 32799905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3644434 ↔ P 32799905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3644434 ≠ iter k 32799905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 790: u = 11 + 790*16 = 12651, B = 7287058, arrivals 80/172. -/
theorem cell3_arrivals :
    iter 80 7287058 = 1 ∧ iter 172 65583521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7287058 ↔ P 65583521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 7287058 = iter 171 65583521 := by
  decide +kernel
/-- Cell 4 at j = 790: u = 19 + 790*32 = 25299, B = 14572306, arrivals 135/146. -/
theorem cell4_arrivals :
    iter 135 14572306 = 1 ∧ iter 146 131150753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14572306 ↔ P 131150753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14572306 ≠ iter k 131150753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 790: u = 3 + 790*64 = 50563, B = 29124370, arrivals 79/174. -/
theorem cell5_arrivals :
    iter 79 29124370 = 1 ∧ iter 174 262119329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29124370 ↔ P 262119329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29124370 ≠ iter k 262119329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 790: u = 99 + 790*128 = 101219, B = 58302226, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 58302226 = 1 ∧ iter 132 524720033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58302226 ↔ P 524720033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 19019. -/
theorem cell6_meet : iter 94 58302226 = iter 94 524720033 := by
  decide +kernel
/-- Cell 7 at j = 790: u = 35 + 790*256 = 202275, B = 116510482, arrivals 176/157. -/
theorem cell7_arrivals :
    iter 176 116510482 = 1 ∧ iter 157 1048594337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116510482 ↔ P 1048594337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 116510482 ≠ iter k 1048594337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 790: u = 419 + 790*512 = 404899, B = 233221906, arrivals 134/131. -/
theorem cell8_arrivals :
    iter 134 233221906 = 1 ∧ iter 131 2098997153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233221906 ↔ P 2098997153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 233221906 ≠ iter k 2098997153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 790: u = 675 + 790*1024 = 809635, B = 466349842, arrivals 86/121. -/
theorem cell9_arrivals :
    iter 86 466349842 = 1 ∧ iter 121 4197148577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466349842 ↔ P 4197148577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 466349842 ≠ iter k 4197148577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 790: u = 163 + 790*2048 = 1618083, B = 932015890, arrivals 206/160. -/
theorem cell10_arrivals :
    iter 206 932015890 = 1 ∧ iter 160 8388143009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932015890 ↔ P 8388143009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 932015890 = iter 205 8388143009 := by
  decide +kernel
/-- Cell 11 at j = 790: u = 1187 + 790*4096 = 3237027, B = 1864527634, arrivals 199/134. -/
theorem cell11_arrivals :
    iter 199 1864527634 = 1 ∧ iter 134 16780748705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1864527634 ↔ P 16780748705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1864527634 ≠ iter k 16780748705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 790: u = 7331 + 790*8192 = 6479011, B = 3731910418, arrivals 135/135. -/
theorem cell12_arrivals :
    iter 135 3731910418 = 1 ∧ iter 135 33587193761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3731910418 ↔ P 33587193761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 40, value 1314965. -/
theorem cell12_meet : iter 40 3731910418 = iter 40 33587193761 := by
  decide +kernel
/-- Cell 13 at j = 790: u = 3235 + 790*16384 = 12946595, B = 7457238802, arrivals 163/171. -/
theorem cell13_arrivals :
    iter 163 7457238802 = 1 ∧ iter 171 67115149217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7457238802 ↔ P 67115149217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 7457238802 = iter 170 67115149217 := by
  decide +kernel
/-- Cell 14 at j = 790: u = 11427 + 790*32768 = 25898147, B = 14917332754, arrivals 137/240. -/
theorem cell14_arrivals :
    iter 137 14917332754 = 1 ∧ iter 240 134255994785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14917332754 ↔ P 134255994785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14917332754 ≠ iter k 134255994785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 790: u = 27811 + 790*131072 = 103574691, B = 59659022098, arrivals 93/166. -/
theorem cell16_arrivals :
    iter 93 59659022098 = 1 ∧ iter 166 536931198881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59659022098 ↔ P 536931198881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 59659022098 ≠ iter k 536931198881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 790: u = 224419 + 790*262144 = 207318179, B = 119415271186, arrivals 186/143. -/
theorem cell17_arrivals :
    iter 186 119415271186 = 1 ∧ iter 143 1074737440673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119415271186 ↔ P 1074737440673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 119415271186 ≠ iter k 1074737440673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 790: u = 93347 + 790*524288 = 414280867, B = 238625779474, arrivals 187/122. -/
theorem cell18_arrivals :
    iter 187 238625779474 = 1 ∧ iter 122 2147632015265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238625779474 ↔ P 2147632015265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 238625779474 ≠ iter k 2147632015265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 790: u = 409824419 + 790*452984832 = 358267841699, B = 206362276818706, arrivals 165/233. -/
theorem cell28_arrivals :
    iter 165 206362276818706 = 1 ∧ iter 233 1857260491368353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206362276818706 ↔ P 1857260491368353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 206362276818706 = iter 232 1857260491368353 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 790: [0, 2, 4, 5, 7, 8, 9, 11, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 910162 ≠ iter k 8191457 ∧
    iter k 3644434 ≠ iter k 32799905 ∧
    iter k 14572306 ≠ iter k 131150753 ∧
    iter k 29124370 ≠ iter k 262119329 ∧
    iter k 116510482 ≠ iter k 1048594337 ∧
    iter k 233221906 ≠ iter k 2098997153 ∧
    iter k 466349842 ≠ iter k 4197148577 ∧
    iter k 1864527634 ≠ iter k 16780748705 ∧
    iter k 14917332754 ≠ iter k 134255994785 ∧
    iter k 59659022098 ≠ iter k 536931198881 ∧
    iter k 119415271186 ≠ iter k 1074737440673 ∧
    iter k 238625779474 ≠ iter k 2147632015265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ790
