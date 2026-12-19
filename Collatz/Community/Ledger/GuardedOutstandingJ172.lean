set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 172.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 172, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 172 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 172.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ172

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










/-- Cell 0 at j = 172: u = 0 + 172*2 = 344, B = 198226, arrivals 94/113. -/
theorem cell0_arrivals :
    iter 94 198226 = 1 ∧ iter 113 1784033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198226 ↔ P 1784033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 198226 ≠ iter k 1784033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 172: u = 1 + 172*4 = 689, B = 396946, arrivals 125/163. -/
theorem cell1_arrivals :
    iter 125 396946 = 1 ∧ iter 163 3572513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396946 ↔ P 3572513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 162, value 2. -/
theorem cell1_meet : iter 162 396946 = iter 162 3572513 := by
  decide +kernel
/-- Cell 2 at j = 172: u = 7 + 172*8 = 1383, B = 796690, arrivals 96/126. -/
theorem cell2_arrivals :
    iter 96 796690 = 1 ∧ iter 126 7170209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796690 ↔ P 7170209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 796690 = iter 125 7170209 := by
  decide +kernel
/-- Cell 3 at j = 172: u = 11 + 172*16 = 2763, B = 1591570, arrivals 146/219. -/
theorem cell3_arrivals :
    iter 146 1591570 = 1 ∧ iter 219 14324129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1591570 ↔ P 14324129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1591570 ≠ iter k 14324129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 172: u = 19 + 172*32 = 5523, B = 3181330, arrivals 128/71. -/
theorem cell4_arrivals :
    iter 128 3181330 = 1 ∧ iter 71 28631969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3181330 ↔ P 28631969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3181330 ≠ iter k 28631969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 172: u = 3 + 172*64 = 11011, B = 6342418, arrivals 194/99. -/
theorem cell5_arrivals :
    iter 194 6342418 = 1 ∧ iter 99 57081761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6342418 ↔ P 57081761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6342418 ≠ iter k 57081761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 172: u = 99 + 172*128 = 22115, B = 12738322, arrivals 73/100. -/
theorem cell6_arrivals :
    iter 73 12738322 = 1 ∧ iter 100 114644897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12738322 ↔ P 114644897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 12738322 ≠ iter k 114644897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 172: u = 35 + 172*256 = 44067, B = 25382674, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 25382674 = 1 ∧ iter 139 228444065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25382674 ↔ P 228444065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2541134. -/
theorem cell7_meet : iter 16 25382674 = iter 16 228444065 := by
  decide +kernel
/-- Cell 8 at j = 172: u = 419 + 172*512 = 88483, B = 50966290, arrivals 75/75. -/
theorem cell8_arrivals :
    iter 75 50966290 = 1 ∧ iter 75 458696609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50966290 ↔ P 458696609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 119. -/
theorem cell8_meet : iter 52 50966290 = iter 52 458696609 := by
  decide +kernel
/-- Cell 9 at j = 172: u = 675 + 172*1024 = 176803, B = 101838610, arrivals 217/217. -/
theorem cell9_arrivals :
    iter 217 101838610 = 1 ∧ iter 217 916547489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101838610 ↔ P 916547489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 6401. -/
theorem cell9_meet : iter 136 101838610 = iter 136 916547489 := by
  decide +kernel
/-- Cell 10 at j = 172: u = 163 + 172*2048 = 352419, B = 202993426, arrivals 123/180. -/
theorem cell10_arrivals :
    iter 123 202993426 = 1 ∧ iter 180 1826940833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202993426 ↔ P 1826940833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 202993426 ≠ iter k 1826940833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 172: u = 1187 + 172*4096 = 705699, B = 406482706, arrivals 108/135. -/
theorem cell11_arrivals :
    iter 108 406482706 = 1 ∧ iter 135 3658344353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406482706 ↔ P 3658344353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 406482706 ≠ iter k 3658344353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 172: u = 7331 + 172*8192 = 1416355, B = 815820562, arrivals 136/144. -/
theorem cell12_arrivals :
    iter 136 815820562 = 1 ∧ iter 144 7342385057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815820562 ↔ P 7342385057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 2. -/
theorem cell12_meet : iter 143 815820562 = iter 143 7342385057 := by
  decide +kernel
/-- Cell 13 at j = 172: u = 3235 + 172*16384 = 2821283, B = 1625059090, arrivals 183/164. -/
theorem cell13_arrivals :
    iter 183 1625059090 = 1 ∧ iter 164 14625531809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1625059090 ↔ P 14625531809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1625059090 ≠ iter k 14625531809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 172: u = 11427 + 172*32768 = 5647523, B = 3252973330, arrivals 165/111. -/
theorem cell14_arrivals :
    iter 165 3252973330 = 1 ∧ iter 111 29276759969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3252973330 ↔ P 29276759969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 3252973330 = iter 164 29276759969 := by
  decide +kernel
/-- Cell 16 at j = 172: u = 27811 + 172*131072 = 22572195, B = 13001584402, arrivals 213/167. -/
theorem cell16_arrivals :
    iter 213 13001584402 = 1 ∧ iter 167 117014259617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13001584402 ↔ P 117014259617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 212, value 2. -/
theorem cell16_meet : iter 212 13001584402 = iter 212 117014259617 := by
  decide +kernel
/-- Cell 17 at j = 172: u = 224419 + 172*262144 = 45313187, B = 26100395794, arrivals 84/225. -/
theorem cell17_arrivals :
    iter 84 26100395794 = 1 ∧ iter 225 234903562145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26100395794 ↔ P 234903562145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 26100395794 ≠ iter k 234903562145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 172: u = 93347 + 172*524288 = 90270883, B = 51996028690, arrivals 131/169. -/
theorem cell18_arrivals :
    iter 131 51996028690 = 1 ∧ iter 169 467964258209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51996028690 ↔ P 467964258209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 51996028690 = iter 168 467964258209 := by
  decide +kernel
/-- Cell 28 at j = 172: u = 409824419 + 172*452984832 = 78323215523, B = 45114172141330, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 45114172141330 = 1 ∧ iter 204 406027549271969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45114172141330 ↔ P 406027549271969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 121, value 6474431. -/
theorem cell28_meet : iter 121 45114172141330 = iter 121 406027549271969 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 172: [0, 3, 4, 5, 6, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 198226 ≠ iter k 1784033 ∧
    iter k 1591570 ≠ iter k 14324129 ∧
    iter k 3181330 ≠ iter k 28631969 ∧
    iter k 6342418 ≠ iter k 57081761 ∧
    iter k 12738322 ≠ iter k 114644897 ∧
    iter k 202993426 ≠ iter k 1826940833 ∧
    iter k 406482706 ≠ iter k 3658344353 ∧
    iter k 1625059090 ≠ iter k 14625531809 ∧
    iter k 26100395794 ≠ iter k 234903562145 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ172
