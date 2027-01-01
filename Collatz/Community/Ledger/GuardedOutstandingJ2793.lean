set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2793.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2793, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2793 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2793.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2793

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










/-- Cell 0 at j = 2793: u = 0 + 2793*2 = 5586, B = 3217618, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3217618 = 1 ∧ iter 98 28958561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3217618 ↔ P 28958561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 692. -/
theorem cell0_meet : iter 74 3217618 = iter 74 28958561 := by
  decide +kernel
/-- Cell 1 at j = 2793: u = 1 + 2793*4 = 11173, B = 6435730, arrivals 53/137. -/
theorem cell1_arrivals :
    iter 53 6435730 = 1 ∧ iter 137 57921569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6435730 ↔ P 57921569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6435730 = iter 136 57921569 := by
  decide +kernel
/-- Cell 2 at j = 2793: u = 7 + 2793*8 = 22351, B = 12874258, arrivals 84/157. -/
theorem cell2_arrivals :
    iter 84 12874258 = 1 ∧ iter 157 115868321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12874258 ↔ P 115868321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12874258 ≠ iter k 115868321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2793: u = 11 + 2793*16 = 44699, B = 25746706, arrivals 153/139. -/
theorem cell3_arrivals :
    iter 153 25746706 = 1 ∧ iter 139 231720353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25746706 ↔ P 231720353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 25746706 = iter 152 231720353 := by
  decide +kernel
/-- Cell 4 at j = 2793: u = 19 + 2793*32 = 89395, B = 51491602, arrivals 159/159. -/
theorem cell4_arrivals :
    iter 159 51491602 = 1 ∧ iter 159 463424417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51491602 ↔ P 463424417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 6192956. -/
theorem cell4_meet : iter 30 51491602 = iter 30 463424417 := by
  decide +kernel
/-- Cell 5 at j = 2793: u = 3 + 2793*64 = 178755, B = 102962962, arrivals 95/95. -/
theorem cell5_arrivals :
    iter 95 102962962 = 1 ∧ iter 95 926666657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102962962 ↔ P 926666657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 29353421. -/
theorem cell5_meet : iter 24 102962962 = iter 24 926666657 := by
  decide +kernel
/-- Cell 6 at j = 2793: u = 99 + 2793*128 = 357603, B = 205979410, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 205979410 = 1 ∧ iter 134 1853814689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205979410 ↔ P 1853814689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 1860104. -/
theorem cell6_meet : iter 48 205979410 = iter 48 1853814689 := by
  decide +kernel
/-- Cell 7 at j = 2793: u = 35 + 2793*256 = 715043, B = 411864850, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 411864850 = 1 ∧ iter 154 3706783649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411864850 ↔ P 3706783649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 61849487. -/
theorem cell7_meet : iter 17 411864850 = iter 17 3706783649 := by
  decide +kernel
/-- Cell 8 at j = 2793: u = 419 + 2793*512 = 1430435, B = 823930642, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 823930642 = 1 ∧ iter 158 7415375777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823930642 ↔ P 7415375777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 46398431. -/
theorem cell8_meet : iter 20 823930642 = iter 20 7415375777 := by
  decide +kernel
/-- Cell 9 at j = 2793: u = 675 + 2793*1024 = 2860707, B = 1647767314, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 1647767314 = 1 ∧ iter 164 14829905825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1647767314 ↔ P 14829905825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 46395785. -/
theorem cell9_meet : iter 21 1647767314 = iter 21 14829905825 := by
  decide +kernel
/-- Cell 10 at j = 2793: u = 163 + 2793*2048 = 5720227, B = 3294850834, arrivals 165/127. -/
theorem cell10_arrivals :
    iter 165 3294850834 = 1 ∧ iter 127 29653657505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3294850834 ↔ P 29653657505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3294850834 = iter 164 29653657505 := by
  decide +kernel
/-- Cell 11 at j = 2793: u = 1187 + 2793*4096 = 11441315, B = 6590197522, arrivals 204/128. -/
theorem cell11_arrivals :
    iter 204 6590197522 = 1 ∧ iter 128 59311777697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6590197522 ↔ P 59311777697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6590197522 = iter 203 59311777697 := by
  decide +kernel
/-- Cell 12 at j = 2793: u = 7331 + 2793*8192 = 22887587, B = 13183250194, arrivals 110/167. -/
theorem cell12_arrivals :
    iter 110 13183250194 = 1 ∧ iter 167 118649251745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13183250194 ↔ P 118649251745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13183250194 ≠ iter k 118649251745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2793: u = 3235 + 2793*16384 = 45763747, B = 26359918354, arrivals 130/111. -/
theorem cell13_arrivals :
    iter 130 26359918354 = 1 ∧ iter 111 237239265185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26359918354 ↔ P 237239265185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26359918354 ≠ iter k 237239265185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2793: u = 11427 + 2793*32768 = 91532451, B = 52722691858, arrivals 169/207. -/
theorem cell14_arrivals :
    iter 169 52722691858 = 1 ∧ iter 207 474504226721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52722691858 ↔ P 474504226721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 52722691858 = iter 206 474504226721 := by
  decide +kernel
/-- Cell 16 at j = 2793: u = 27811 + 2793*131072 = 366111907, B = 210880458514, arrivals 114/182. -/
theorem cell16_arrivals :
    iter 114 210880458514 = 1 ∧ iter 182 1897924126625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210880458514 ↔ P 1897924126625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 210880458514 = iter 181 1897924126625 := by
  decide +kernel
/-- Cell 17 at j = 2793: u = 224419 + 2793*262144 = 732392611, B = 421858144018, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 421858144018 = 1 ∧ iter 172 3796723296161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421858144018 ↔ P 3796723296161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 4645145. -/
theorem cell17_meet : iter 45 421858144018 = iter 45 3796723296161 := by
  decide +kernel
/-- Cell 18 at j = 2793: u = 93347 + 2793*524288 = 1464429731, B = 843511525138, arrivals 211/230. -/
theorem cell18_arrivals :
    iter 211 843511525138 = 1 ∧ iter 230 7591603726241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843511525138 ↔ P 7591603726241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 843511525138 ≠ iter k 7591603726241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2793: u = 409824419 + 2793*452984832 = 1265596460195, B = 728983561072402, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 728983561072402 = 1 ∧ iter 243 6560852049651617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728983561072402 ↔ P 6560852049651617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 163, value 248825. -/
theorem cell28_meet : iter 163 728983561072402 = iter 163 6560852049651617 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2793: [2, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12874258 ≠ iter k 115868321 ∧
    iter k 13183250194 ≠ iter k 118649251745 ∧
    iter k 26359918354 ≠ iter k 237239265185 ∧
    iter k 843511525138 ≠ iter k 7591603726241 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2793
