set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 402.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 402, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 402 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 402.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ402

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










/-- Cell 0 at j = 402: u = 0 + 402*2 = 804, B = 463186, arrivals 176/76. -/
theorem cell0_arrivals :
    iter 176 463186 = 1 ∧ iter 76 4168673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463186 ↔ P 4168673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 463186 = iter 175 4168673 := by
  decide +kernel
/-- Cell 1 at j = 402: u = 1 + 402*4 = 1609, B = 926866, arrivals 150/120. -/
theorem cell1_arrivals :
    iter 150 926866 = 1 ∧ iter 120 8341793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926866 ↔ P 8341793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 926866 = iter 149 8341793 := by
  decide +kernel
/-- Cell 2 at j = 402: u = 7 + 402*8 = 3223, B = 1856530, arrivals 113/124. -/
theorem cell2_arrivals :
    iter 113 1856530 = 1 ∧ iter 124 16708769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1856530 ↔ P 16708769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1856530 ≠ iter k 16708769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 402: u = 11 + 402*16 = 6443, B = 3711250, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 3711250 = 1 ∧ iter 122 33401249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3711250 ↔ P 33401249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 31385. -/
theorem cell3_meet : iter 37 3711250 = iter 37 33401249 := by
  decide +kernel
/-- Cell 4 at j = 402: u = 19 + 402*32 = 12883, B = 7420690, arrivals 115/142. -/
theorem cell4_arrivals :
    iter 115 7420690 = 1 ∧ iter 142 66786209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7420690 ↔ P 66786209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7420690 ≠ iter k 66786209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 402: u = 3 + 402*64 = 25731, B = 14821138, arrivals 81/111. -/
theorem cell5_arrivals :
    iter 81 14821138 = 1 ∧ iter 111 133390241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14821138 ↔ P 133390241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 14821138 = iter 110 133390241 := by
  decide +kernel
/-- Cell 6 at j = 402: u = 99 + 402*128 = 51555, B = 29695762, arrivals 201/201. -/
theorem cell6_arrivals :
    iter 201 29695762 = 1 ∧ iter 201 267261857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29695762 ↔ P 267261857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2821961. -/
theorem cell6_meet : iter 24 29695762 = iter 24 267261857 := by
  decide +kernel
/-- Cell 7 at j = 402: u = 35 + 402*256 = 102947, B = 59297554, arrivals 83/145. -/
theorem cell7_arrivals :
    iter 83 59297554 = 1 ∧ iter 145 533677985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59297554 ↔ P 533677985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 59297554 = iter 144 533677985 := by
  decide +kernel
/-- Cell 8 at j = 402: u = 419 + 402*512 = 206243, B = 118796050, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 118796050 = 1 ∧ iter 146 1069164449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118796050 ↔ P 1069164449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 20069471. -/
theorem cell8_meet : iter 20 118796050 = iter 20 1069164449 := by
  decide +kernel
/-- Cell 9 at j = 402: u = 675 + 402*1024 = 412323, B = 237498130, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 237498130 = 1 ∧ iter 139 2137483169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237498130 ↔ P 2137483169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 7523075. -/
theorem cell9_meet : iter 24 237498130 = iter 24 2137483169 := by
  decide +kernel
/-- Cell 10 at j = 402: u = 163 + 402*2048 = 823459, B = 474312466, arrivals 67/86. -/
theorem cell10_arrivals :
    iter 67 474312466 = 1 ∧ iter 86 4268812193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474312466 ↔ P 4268812193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 474312466 ≠ iter k 4268812193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 402: u = 1187 + 402*4096 = 1647779, B = 949120786, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 949120786 = 1 ∧ iter 117 8542087073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949120786 ↔ P 8542087073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 4285529. -/
theorem cell11_meet : iter 49 949120786 = iter 49 8542087073 := by
  decide +kernel
/-- Cell 12 at j = 402: u = 7331 + 402*8192 = 3300515, B = 1901096722, arrivals 131/169. -/
theorem cell12_arrivals :
    iter 131 1901096722 = 1 ∧ iter 169 17109870497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1901096722 ↔ P 17109870497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 1901096722 = iter 168 17109870497 := by
  decide +kernel
/-- Cell 13 at j = 402: u = 3235 + 402*16384 = 6589603, B = 3795611410, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 3795611410 = 1 ∧ iter 143 34160502689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3795611410 ↔ P 34160502689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 25796. -/
theorem cell13_meet : iter 98 3795611410 = iter 98 34160502689 := by
  decide +kernel
/-- Cell 14 at j = 402: u = 11427 + 402*32768 = 13184163, B = 7594077970, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 7594077970 = 1 ∧ iter 152 68346701729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7594077970 ↔ P 68346701729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 28640. -/
theorem cell14_meet : iter 83 7594077970 = iter 83 68346701729 := by
  decide +kernel
/-- Cell 16 at j = 402: u = 27811 + 402*131072 = 52718755, B = 30366002962, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 30366002962 = 1 ∧ iter 108 273294026657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30366002962 ↔ P 273294026657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 33816242. -/
theorem cell16_meet : iter 32 30366002962 = iter 32 273294026657 := by
  decide +kernel
/-- Cell 17 at j = 402: u = 224419 + 402*262144 = 105606307, B = 60829232914, arrivals 166/166. -/
theorem cell17_arrivals :
    iter 166 60829232914 = 1 ∧ iter 166 547463096225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60829232914 ↔ P 547463096225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 182. -/
theorem cell17_meet : iter 106 60829232914 = iter 106 547463096225 := by
  decide +kernel
/-- Cell 18 at j = 402: u = 93347 + 402*524288 = 210857123, B = 121453702930, arrivals 232/232. -/
theorem cell18_arrivals :
    iter 232 121453702930 = 1 ∧ iter 232 1093083326369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121453702930 ↔ P 1093083326369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 330527. -/
theorem cell18_meet : iter 112 121453702930 = iter 112 1093083326369 := by
  decide +kernel
/-- Cell 28 at j = 402: u = 409824419 + 402*452984832 = 182509726883, B = 105125602684690, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 105125602684690 = 1 ∧ iter 180 946130424162209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105125602684690 ↔ P 946130424162209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 11720234756. -/
theorem cell28_meet : iter 48 105125602684690 = iter 48 946130424162209 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 402: [2, 4, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1856530 ≠ iter k 16708769 ∧
    iter k 7420690 ≠ iter k 66786209 ∧
    iter k 474312466 ≠ iter k 4268812193 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ402
