set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 430.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 430, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 430 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 430.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ430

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










/-- Cell 0 at j = 430: u = 0 + 430*2 = 860, B = 495442, arrivals 184/184. -/
theorem cell0_arrivals :
    iter 184 495442 = 1 ∧ iter 184 4458977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495442 ↔ P 4458977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 188327. -/
theorem cell0_meet : iter 22 495442 = iter 22 4458977 := by
  decide +kernel
/-- Cell 1 at j = 430: u = 1 + 430*4 = 1721, B = 991378, arrivals 66/82. -/
theorem cell1_arrivals :
    iter 66 991378 = 1 ∧ iter 82 8922401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991378 ↔ P 8922401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 991378 = iter 81 8922401 := by
  decide +kernel
/-- Cell 2 at j = 430: u = 7 + 430*8 = 3447, B = 1985554, arrivals 83/186. -/
theorem cell2_arrivals :
    iter 83 1985554 = 1 ∧ iter 186 17869985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1985554 ↔ P 17869985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1985554 ≠ iter k 17869985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 430: u = 11 + 430*16 = 6891, B = 3969298, arrivals 84/133. -/
theorem cell3_arrivals :
    iter 84 3969298 = 1 ∧ iter 133 35723681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3969298 ↔ P 35723681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3969298 ≠ iter k 35723681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 430: u = 19 + 430*32 = 13779, B = 7936786, arrivals 85/112. -/
theorem cell4_arrivals :
    iter 85 7936786 = 1 ∧ iter 112 71431073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7936786 ↔ P 71431073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7936786 ≠ iter k 71431073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 430: u = 3 + 430*64 = 27523, B = 15853330, arrivals 132/189. -/
theorem cell5_arrivals :
    iter 132 15853330 = 1 ∧ iter 189 142679969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15853330 ↔ P 142679969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15853330 ≠ iter k 142679969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 430: u = 99 + 430*128 = 55139, B = 31760146, arrivals 117/114. -/
theorem cell6_arrivals :
    iter 117 31760146 = 1 ∧ iter 114 285841313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31760146 ↔ P 285841313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 31760146 ≠ iter k 285841313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 430: u = 35 + 430*256 = 110115, B = 63426322, arrivals 145/88. -/
theorem cell7_arrivals :
    iter 145 63426322 = 1 ∧ iter 88 570836897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63426322 ↔ P 570836897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 63426322 ≠ iter k 570836897 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 430: u = 419 + 430*512 = 220579, B = 127053586, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 127053586 = 1 ∧ iter 192 1143482273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127053586 ↔ P 1143482273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 14309669. -/
theorem cell8_meet : iter 19 127053586 = iter 19 1143482273 := by
  decide +kernel
/-- Cell 9 at j = 430: u = 675 + 430*1024 = 440995, B = 254013202, arrivals 104/139. -/
theorem cell9_arrivals :
    iter 104 254013202 = 1 ∧ iter 139 2286118817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254013202 ↔ P 2286118817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 254013202 ≠ iter k 2286118817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 430: u = 163 + 430*2048 = 880803, B = 507342610, arrivals 148/175. -/
theorem cell10_arrivals :
    iter 148 507342610 = 1 ∧ iter 175 4566083489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507342610 ↔ P 4566083489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 507342610 ≠ iter k 4566083489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 430: u = 1187 + 430*4096 = 1762467, B = 1015181074, arrivals 73/195. -/
theorem cell11_arrivals :
    iter 73 1015181074 = 1 ∧ iter 195 9136629665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015181074 ↔ P 9136629665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 1015181074 = iter 194 9136629665 := by
  decide +kernel
/-- Cell 12 at j = 430: u = 7331 + 430*8192 = 3529891, B = 2033217298, arrivals 93/120. -/
theorem cell12_arrivals :
    iter 93 2033217298 = 1 ∧ iter 120 18298955681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2033217298 ↔ P 18298955681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2033217298 ≠ iter k 18298955681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 430: u = 3235 + 430*16384 = 7048355, B = 4059852562, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 4059852562 = 1 ∧ iter 159 36538673057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4059852562 ↔ P 36538673057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 40690262. -/
theorem cell13_meet : iter 32 4059852562 = iter 32 36538673057 := by
  decide +kernel
/-- Cell 14 at j = 430: u = 11427 + 430*32768 = 14101667, B = 8122560274, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 8122560274 = 1 ∧ iter 152 73103042465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8122560274 ↔ P 73103042465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 92, value 182. -/
theorem cell14_meet : iter 92 8122560274 = iter 92 73103042465 := by
  decide +kernel
/-- Cell 16 at j = 430: u = 27811 + 430*131072 = 56388771, B = 32479932178, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 32479932178 = 1 ∧ iter 154 292319389601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32479932178 ↔ P 292319389601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 54255539. -/
theorem cell16_meet : iter 33 32479932178 = iter 33 292319389601 := by
  decide +kernel
/-- Cell 17 at j = 430: u = 224419 + 430*262144 = 112946339, B = 65057091346, arrivals 136/266. -/
theorem cell17_arrivals :
    iter 136 65057091346 = 1 ∧ iter 266 585513822113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65057091346 ↔ P 585513822113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 65057091346 = iter 265 585513822113 := by
  decide +kernel
/-- Cell 18 at j = 430: u = 93347 + 430*524288 = 225537187, B = 129909419794, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 129909419794 = 1 ∧ iter 202 1169184778145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129909419794 ↔ P 1169184778145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 96, value 392384. -/
theorem cell18_meet : iter 96 129909419794 = iter 96 1169184778145 := by
  decide +kernel
/-- Cell 28 at j = 430: u = 409824419 + 430*452984832 = 195193302179, B = 112431342055186, arrivals 291/291. -/
theorem cell28_arrivals :
    iter 291 112431342055186 = 1 ∧ iter 291 1011882078496673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112431342055186 ↔ P 1011882078496673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 40520. -/
theorem cell28_meet : iter 239 112431342055186 = iter 239 1011882078496673 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 430: [2, 3, 4, 5, 6, 7, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1985554 ≠ iter k 17869985 ∧
    iter k 3969298 ≠ iter k 35723681 ∧
    iter k 7936786 ≠ iter k 71431073 ∧
    iter k 15853330 ≠ iter k 142679969 ∧
    iter k 31760146 ≠ iter k 285841313 ∧
    iter k 63426322 ≠ iter k 570836897 ∧
    iter k 254013202 ≠ iter k 2286118817 ∧
    iter k 507342610 ≠ iter k 4566083489 ∧
    iter k 2033217298 ≠ iter k 18298955681 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ430
