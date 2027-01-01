set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 503.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 503, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 503 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 503.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ503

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










/-- Cell 0 at j = 503: u = 0 + 503*2 = 1006, B = 579538, arrivals 124/70. -/
theorem cell0_arrivals :
    iter 124 579538 = 1 ∧ iter 70 5215841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579538 ↔ P 5215841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 579538 = iter 123 5215841 := by
  decide +kernel
/-- Cell 1 at j = 503: u = 1 + 503*4 = 2013, B = 1159570, arrivals 60/209. -/
theorem cell1_arrivals :
    iter 60 1159570 = 1 ∧ iter 209 10436129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159570 ↔ P 10436129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1159570 ≠ iter k 10436129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 503: u = 7 + 503*8 = 4031, B = 2321938, arrivals 107/61. -/
theorem cell2_arrivals :
    iter 107 2321938 = 1 ∧ iter 61 20897441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2321938 ↔ P 20897441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 2321938 = iter 106 20897441 := by
  decide +kernel
/-- Cell 3 at j = 503: u = 11 + 503*16 = 8059, B = 4642066, arrivals 108/108. -/
theorem cell3_arrivals :
    iter 108 4642066 = 1 ∧ iter 108 41778593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4642066 ↔ P 41778593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 157025. -/
theorem cell3_meet : iter 35 4642066 = iter 35 41778593 := by
  decide +kernel
/-- Cell 4 at j = 503: u = 19 + 503*32 = 16115, B = 9282322, arrivals 120/128. -/
theorem cell4_arrivals :
    iter 120 9282322 = 1 ∧ iter 128 83540897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9282322 ↔ P 83540897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 9282322 = iter 127 83540897 := by
  decide +kernel
/-- Cell 5 at j = 503: u = 3 + 503*64 = 32195, B = 18544402, arrivals 110/137. -/
theorem cell5_arrivals :
    iter 110 18544402 = 1 ∧ iter 137 166899617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18544402 ↔ P 166899617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18544402 ≠ iter k 166899617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 503: u = 99 + 503*128 = 64483, B = 37142290, arrivals 111/73. -/
theorem cell6_arrivals :
    iter 111 37142290 = 1 ∧ iter 73 334280609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37142290 ↔ P 334280609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 110, value 2. -/
theorem cell6_meet : iter 110 37142290 = iter 110 334280609 := by
  decide +kernel
/-- Cell 7 at j = 503: u = 35 + 503*256 = 128803, B = 74190610, arrivals 96/74. -/
theorem cell7_arrivals :
    iter 96 74190610 = 1 ∧ iter 74 667715489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74190610 ↔ P 667715489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 95, value 2. -/
theorem cell7_meet : iter 95 74190610 = iter 95 667715489 := by
  decide +kernel
/-- Cell 8 at j = 503: u = 419 + 503*512 = 257955, B = 148582162, arrivals 113/75. -/
theorem cell8_arrivals :
    iter 113 148582162 = 1 ∧ iter 75 1337239457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148582162 ↔ P 1337239457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 112, value 2. -/
theorem cell8_meet : iter 112 148582162 = iter 112 1337239457 := by
  decide +kernel
/-- Cell 9 at j = 503: u = 675 + 503*1024 = 515747, B = 297070354, arrivals 198/76. -/
theorem cell9_arrivals :
    iter 198 297070354 = 1 ∧ iter 76 2673633185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297070354 ↔ P 2673633185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 197, value 2. -/
theorem cell9_meet : iter 197 297070354 = iter 197 2673633185 := by
  decide +kernel
/-- Cell 10 at j = 503: u = 163 + 503*2048 = 1030307, B = 593456914, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 593456914 = 1 ∧ iter 145 5341112225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593456914 ↔ P 5341112225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 1154. -/
theorem cell10_meet : iter 122 593456914 = iter 122 5341112225 := by
  decide +kernel
/-- Cell 11 at j = 503: u = 1187 + 503*4096 = 2061475, B = 1187409682, arrivals 78/219. -/
theorem cell11_arrivals :
    iter 78 1187409682 = 1 ∧ iter 219 10686687137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187409682 ↔ P 10686687137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1187409682 ≠ iter k 10686687137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 503: u = 7331 + 503*8192 = 4127907, B = 2377674514, arrivals 193/166. -/
theorem cell12_arrivals :
    iter 193 2377674514 = 1 ∧ iter 166 21399070625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2377674514 ↔ P 21399070625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2377674514 ≠ iter k 21399070625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 503: u = 3235 + 503*16384 = 8244387, B = 4748766994, arrivals 202/213. -/
theorem cell13_arrivals :
    iter 202 4748766994 = 1 ∧ iter 213 42738902945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4748766994 ↔ P 42738902945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4748766994 ≠ iter k 42738902945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 503: u = 11427 + 503*32768 = 16493731, B = 9500389138, arrivals 138/279. -/
theorem cell14_arrivals :
    iter 138 9500389138 = 1 ∧ iter 279 85503502241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9500389138 ↔ P 85503502241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9500389138 ≠ iter k 85503502241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 503: u = 27811 + 503*131072 = 65957027, B = 37991247634, arrivals 205/121. -/
theorem cell16_arrivals :
    iter 205 37991247634 = 1 ∧ iter 121 341921228705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37991247634 ↔ P 341921228705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 204, value 2. -/
theorem cell16_meet : iter 204 37991247634 = iter 204 341921228705 := by
  decide +kernel
/-- Cell 17 at j = 503: u = 224419 + 503*262144 = 132082851, B = 76079722258, arrivals 122/122. -/
theorem cell17_arrivals :
    iter 122 76079722258 = 1 ∧ iter 122 684717500321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76079722258 ↔ P 684717500321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 119414. -/
theorem cell17_meet : iter 70 76079722258 = iter 70 684717500321 := by
  decide +kernel
/-- Cell 18 at j = 503: u = 93347 + 503*524288 = 263810211, B = 151954681618, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 151954681618 = 1 ∧ iter 134 1367592134561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151954681618 ↔ P 1367592134561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 1411760. -/
theorem cell18_meet : iter 50 151954681618 = iter 50 1367592134561 := by
  decide +kernel
/-- Cell 28 at j = 503: u = 409824419 + 503*452984832 = 228261194915, B = 131478448271122, arrivals 204/231. -/
theorem cell28_arrivals :
    iter 204 131478448271122 = 1 ∧ iter 231 1183306034440097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131478448271122 ↔ P 1183306034440097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 131478448271122 ≠ iter k 1183306034440097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 503: [1, 5, 11, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1159570 ≠ iter k 10436129 ∧
    iter k 18544402 ≠ iter k 166899617 ∧
    iter k 1187409682 ≠ iter k 10686687137 ∧
    iter k 2377674514 ≠ iter k 21399070625 ∧
    iter k 4748766994 ≠ iter k 42738902945 ∧
    iter k 9500389138 ≠ iter k 85503502241 ∧
    iter k 131478448271122 ≠ iter k 1183306034440097 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ503
