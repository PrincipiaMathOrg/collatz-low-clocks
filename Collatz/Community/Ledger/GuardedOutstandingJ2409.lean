set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2409.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2409, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2409 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2409.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2409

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










/-- Cell 0 at j = 2409: u = 0 + 2409*2 = 4818, B = 2775250, arrivals 74/139. -/
theorem cell0_arrivals :
    iter 74 2775250 = 1 ∧ iter 139 24977249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2775250 ↔ P 24977249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2775250 ≠ iter k 24977249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2409: u = 1 + 2409*4 = 9637, B = 5550994, arrivals 140/197. -/
theorem cell1_arrivals :
    iter 140 5550994 = 1 ∧ iter 197 49958945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5550994 ↔ P 49958945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5550994 ≠ iter k 49958945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2409: u = 7 + 2409*8 = 19279, B = 11104786, arrivals 141/141. -/
theorem cell2_arrivals :
    iter 141 11104786 = 1 ∧ iter 141 99943073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11104786 ↔ P 99943073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 240950. -/
theorem cell2_meet : iter 61 11104786 = iter 61 99943073 := by
  decide +kernel
/-- Cell 3 at j = 2409: u = 11 + 2409*16 = 38555, B = 22207762, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 22207762 = 1 ∧ iter 134 199869857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22207762 ↔ P 199869857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 68, value 47. -/
theorem cell3_meet : iter 68 22207762 = iter 68 199869857 := by
  decide +kernel
/-- Cell 4 at j = 2409: u = 19 + 2409*32 = 77107, B = 44413714, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 44413714 = 1 ∧ iter 135 399723425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44413714 ↔ P 399723425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 3165446. -/
theorem cell4_meet : iter 26 44413714 = iter 26 399723425 := by
  decide +kernel
/-- Cell 5 at j = 2409: u = 3 + 2409*64 = 154179, B = 88807186, arrivals 98/101. -/
theorem cell5_arrivals :
    iter 98 88807186 = 1 ∧ iter 101 799264673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88807186 ↔ P 799264673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88807186 ≠ iter k 799264673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2409: u = 99 + 2409*128 = 308451, B = 177667858, arrivals 183/99. -/
theorem cell6_arrivals :
    iter 183 177667858 = 1 ∧ iter 99 1599010721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177667858 ↔ P 1599010721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 177667858 = iter 182 1599010721 := by
  decide +kernel
/-- Cell 7 at j = 2409: u = 35 + 2409*256 = 616739, B = 355241746, arrivals 203/203. -/
theorem cell7_arrivals :
    iter 203 355241746 = 1 ∧ iter 203 3197175713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355241746 ↔ P 3197175713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 53346431. -/
theorem cell7_meet : iter 17 355241746 = iter 17 3197175713 := by
  decide +kernel
/-- Cell 8 at j = 2409: u = 419 + 2409*512 = 1233827, B = 710684434, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 710684434 = 1 ∧ iter 101 6396159905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710684434 ↔ P 6396159905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 40021139. -/
theorem cell8_meet : iter 20 710684434 = iter 20 6396159905 := by
  decide +kernel
/-- Cell 9 at j = 2409: u = 675 + 2409*1024 = 2467491, B = 1421274898, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1421274898 = 1 ∧ iter 140 12791474081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1421274898 ↔ P 12791474081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 40018493. -/
theorem cell9_meet : iter 21 1421274898 = iter 21 12791474081 := by
  decide +kernel
/-- Cell 10 at j = 2409: u = 163 + 2409*2048 = 4933795, B = 2841866002, arrivals 149/117. -/
theorem cell10_arrivals :
    iter 149 2841866002 = 1 ∧ iter 117 25576794017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2841866002 ↔ P 25576794017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2841866002 = iter 148 25576794017 := by
  decide +kernel
/-- Cell 11 at j = 2409: u = 1187 + 2409*4096 = 9868451, B = 5684227858, arrivals 118/172. -/
theorem cell11_arrivals :
    iter 118 5684227858 = 1 ∧ iter 172 51158050721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5684227858 ↔ P 51158050721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5684227858 = iter 171 51158050721 := by
  decide +kernel
/-- Cell 12 at j = 2409: u = 7331 + 2409*8192 = 19741859, B = 11371310866, arrivals 162/151. -/
theorem cell12_arrivals :
    iter 162 11371310866 = 1 ∧ iter 151 102341797793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11371310866 ↔ P 102341797793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11371310866 ≠ iter k 102341797793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2409: u = 3235 + 2409*16384 = 39472291, B = 22736039698, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 22736039698 = 1 ∧ iter 144 204624357281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22736039698 ↔ P 204624357281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 48067202. -/
theorem cell13_meet : iter 39 22736039698 = iter 39 204624357281 := by
  decide +kernel
/-- Cell 14 at j = 2409: u = 11427 + 2409*32768 = 78949539, B = 45474934546, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 45474934546 = 1 ∧ iter 153 409274410913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45474934546 ↔ P 409274410913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 3802430. -/
theorem cell14_meet : iter 50 45474934546 = iter 50 409274410913 := by
  decide +kernel
/-- Cell 16 at j = 2409: u = 27811 + 2409*131072 = 315780259, B = 181889429266, arrivals 147/220. -/
theorem cell16_arrivals :
    iter 147 181889429266 = 1 ∧ iter 220 1637004863393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181889429266 ↔ P 1637004863393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 181889429266 ≠ iter k 1637004863393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2409: u = 224419 + 2409*262144 = 631729315, B = 363876085522, arrivals 156/251. -/
theorem cell17_arrivals :
    iter 156 363876085522 = 1 ∧ iter 251 3274884769697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363876085522 ↔ P 3274884769697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 363876085522 ≠ iter k 3274884769697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2409: u = 93347 + 2409*524288 = 1263103139, B = 727547408146, arrivals 214/179. -/
theorem cell18_arrivals :
    iter 214 727547408146 = 1 ∧ iter 179 6547926673313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727547408146 ↔ P 6547926673313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 727547408146 ≠ iter k 6547926673313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2409: u = 409824419 + 2409*452984832 = 1091650284707, B = 628790563991314, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 628790563991314 = 1 ∧ iter 200 5659115075921825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628790563991314 ↔ P 5659115075921825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 120, value 742709. -/
theorem cell28_meet : iter 120 628790563991314 = iter 120 5659115075921825 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2409: [0, 1, 5, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2775250 ≠ iter k 24977249 ∧
    iter k 5550994 ≠ iter k 49958945 ∧
    iter k 88807186 ≠ iter k 799264673 ∧
    iter k 11371310866 ≠ iter k 102341797793 ∧
    iter k 181889429266 ≠ iter k 1637004863393 ∧
    iter k 363876085522 ≠ iter k 3274884769697 ∧
    iter k 727547408146 ≠ iter k 6547926673313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2409
