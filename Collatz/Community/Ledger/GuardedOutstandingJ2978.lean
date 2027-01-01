set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2978.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2978, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2978 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2978.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2978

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










/-- Cell 0 at j = 2978: u = 0 + 2978*2 = 5956, B = 3430738, arrivals 55/125. -/
theorem cell0_arrivals :
    iter 55 3430738 = 1 ∧ iter 125 30876641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3430738 ↔ P 30876641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3430738 = iter 124 30876641 := by
  decide +kernel
/-- Cell 1 at j = 2978: u = 1 + 2978*4 = 11913, B = 6861970, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 6861970 = 1 ∧ iter 88 61757729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6861970 ↔ P 61757729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 173. -/
theorem cell1_meet : iter 66 6861970 = iter 66 61757729 := by
  decide +kernel
/-- Cell 2 at j = 2978: u = 7 + 2978*8 = 23831, B = 13726738, arrivals 184/157. -/
theorem cell2_arrivals :
    iter 184 13726738 = 1 ∧ iter 157 123540641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13726738 ↔ P 123540641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13726738 ≠ iter k 123540641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2978: u = 11 + 2978*16 = 47659, B = 27451666, arrivals 90/82. -/
theorem cell3_arrivals :
    iter 90 27451666 = 1 ∧ iter 82 247064993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27451666 ↔ P 247064993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 2. -/
theorem cell3_meet : iter 89 27451666 = iter 89 247064993 := by
  decide +kernel
/-- Cell 4 at j = 2978: u = 19 + 2978*32 = 95315, B = 54901522, arrivals 167/224. -/
theorem cell4_arrivals :
    iter 167 54901522 = 1 ∧ iter 224 494113697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54901522 ↔ P 494113697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54901522 ≠ iter k 494113697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2978: u = 3 + 2978*64 = 190595, B = 109782802, arrivals 149/130. -/
theorem cell5_arrivals :
    iter 149 109782802 = 1 ∧ iter 130 988045217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109782802 ↔ P 988045217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109782802 ≠ iter k 988045217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2978: u = 99 + 2978*128 = 381283, B = 219619090, arrivals 142/169. -/
theorem cell6_arrivals :
    iter 142 219619090 = 1 ∧ iter 169 1976571809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219619090 ↔ P 1976571809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219619090 ≠ iter k 1976571809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2978: u = 35 + 2978*256 = 762403, B = 439144210, arrivals 235/62. -/
theorem cell7_arrivals :
    iter 235 439144210 = 1 ∧ iter 62 3952297889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439144210 ↔ P 3952297889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 439144210 ≠ iter k 3952297889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2978: u = 419 + 2978*512 = 1525155, B = 878489362, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 878489362 = 1 ∧ iter 95 7906404257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878489362 ↔ P 7906404257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 1100594. -/
theorem cell8_meet : iter 35 878489362 = iter 35 7906404257 := by
  decide +kernel
/-- Cell 9 at j = 2978: u = 675 + 2978*1024 = 3050147, B = 1756884754, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1756884754 = 1 ∧ iter 134 15811962785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1756884754 ↔ P 15811962785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 77, value 1272116. -/
theorem cell9_meet : iter 77 1756884754 = iter 77 15811962785 := by
  decide +kernel
/-- Cell 10 at j = 2978: u = 163 + 2978*2048 = 6099107, B = 3513085714, arrivals 135/200. -/
theorem cell10_arrivals :
    iter 135 3513085714 = 1 ∧ iter 200 31617771425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3513085714 ↔ P 31617771425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3513085714 ≠ iter k 31617771425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2978: u = 1187 + 2978*4096 = 12199075, B = 7026667282, arrivals 231/120. -/
theorem cell11_arrivals :
    iter 231 7026667282 = 1 ∧ iter 120 63240005537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7026667282 ↔ P 63240005537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7026667282 ≠ iter k 63240005537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2978: u = 7331 + 2978*8192 = 24403107, B = 14056189714, arrivals 240/137. -/
theorem cell12_arrivals :
    iter 240 14056189714 = 1 ∧ iter 137 126505707425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14056189714 ↔ P 126505707425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14056189714 ≠ iter k 126505707425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2978: u = 3235 + 2978*16384 = 48794787, B = 28105797394, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 28105797394 = 1 ∧ iter 122 252952176545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28105797394 ↔ P 252952176545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 37730. -/
theorem cell13_meet : iter 94 28105797394 = iter 94 252952176545 := by
  decide +kernel
/-- Cell 14 at j = 2978: u = 11427 + 2978*32768 = 97594531, B = 56214449938, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 56214449938 = 1 ∧ iter 169 505930049441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56214449938 ↔ P 505930049441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 97, value 2292158. -/
theorem cell14_meet : iter 97 56214449938 = iter 97 505930049441 := by
  decide +kernel
/-- Cell 16 at j = 2978: u = 27811 + 2978*131072 = 390360227, B = 224847490834, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 224847490834 = 1 ∧ iter 141 2023627417505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224847490834 ↔ P 2023627417505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 100, value 4718. -/
theorem cell16_meet : iter 100 224847490834 = iter 100 2023627417505 := by
  decide +kernel
/-- Cell 17 at j = 2978: u = 224419 + 2978*262144 = 780889251, B = 449792208658, arrivals 226/329. -/
theorem cell17_arrivals :
    iter 226 449792208658 = 1 ∧ iter 329 4048129877921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449792208658 ↔ P 4048129877921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 449792208658 ≠ iter k 4048129877921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2978: u = 93347 + 2978*524288 = 1561423011, B = 899379654418, arrivals 127/227. -/
theorem cell18_arrivals :
    iter 127 899379654418 = 1 ∧ iter 227 8094416889761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899379654418 ↔ P 8094416889761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 899379654418 = iter 226 8094416889761 := by
  decide +kernel
/-- Cell 28 at j = 2978: u = 409824419 + 2978*452984832 = 1349398654115, B = 777253624770322, arrivals 148/251. -/
theorem cell28_arrivals :
    iter 148 777253624770322 = 1 ∧ iter 251 6995282622932897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777253624770322 ↔ P 6995282622932897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 777253624770322 ≠ iter k 6995282622932897 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2978: [2, 4, 5, 6, 7, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13726738 ≠ iter k 123540641 ∧
    iter k 54901522 ≠ iter k 494113697 ∧
    iter k 109782802 ≠ iter k 988045217 ∧
    iter k 219619090 ≠ iter k 1976571809 ∧
    iter k 439144210 ≠ iter k 3952297889 ∧
    iter k 3513085714 ≠ iter k 31617771425 ∧
    iter k 7026667282 ≠ iter k 63240005537 ∧
    iter k 14056189714 ≠ iter k 126505707425 ∧
    iter k 449792208658 ≠ iter k 4048129877921 ∧
    iter k 777253624770322 ≠ iter k 6995282622932897 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2978
