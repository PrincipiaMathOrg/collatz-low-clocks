set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3948.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3948, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3948 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3948.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3948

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










/-- Cell 0 at j = 3948: u = 0 + 3948*2 = 7896, B = 4548178, arrivals 81/146. -/
theorem cell0_arrivals :
    iter 81 4548178 = 1 ∧ iter 146 40933601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4548178 ↔ P 40933601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4548178 ≠ iter k 40933601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3948: u = 1 + 3948*4 = 15793, B = 9096850, arrivals 147/185. -/
theorem cell1_arrivals :
    iter 147 9096850 = 1 ∧ iter 185 81871649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9096850 ↔ P 81871649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 9096850 = iter 184 81871649 := by
  decide +kernel
/-- Cell 2 at j = 3948: u = 7 + 3948*8 = 31591, B = 18196498, arrivals 75/167. -/
theorem cell2_arrivals :
    iter 75 18196498 = 1 ∧ iter 167 163768481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18196498 ↔ P 163768481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18196498 = iter 166 163768481 := by
  decide +kernel
/-- Cell 3 at j = 3948: u = 11 + 3948*16 = 63179, B = 36391186, arrivals 149/141. -/
theorem cell3_arrivals :
    iter 149 36391186 = 1 ∧ iter 141 327520673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36391186 ↔ P 327520673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 36391186 = iter 148 327520673 := by
  decide +kernel
/-- Cell 4 at j = 3948: u = 19 + 3948*32 = 126355, B = 72780562, arrivals 85/150. -/
theorem cell4_arrivals :
    iter 85 72780562 = 1 ∧ iter 150 655025057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72780562 ↔ P 655025057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72780562 ≠ iter k 655025057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3948: u = 3 + 3948*64 = 252675, B = 145540882, arrivals 151/86. -/
theorem cell5_arrivals :
    iter 151 145540882 = 1 ∧ iter 86 1309867937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145540882 ↔ P 1309867937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145540882 ≠ iter k 1309867937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3948: u = 99 + 3948*128 = 505443, B = 291135250, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 291135250 = 1 ∧ iter 171 2620217249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291135250 ↔ P 2620217249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 7781150. -/
theorem cell6_meet : iter 29 291135250 = iter 29 2620217249 := by
  decide +kernel
/-- Cell 7 at j = 3948: u = 35 + 3948*256 = 1010723, B = 582176530, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 582176530 = 1 ∧ iter 172 5239588769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582176530 ↔ P 5239588769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58283390. -/
theorem cell7_meet : iter 16 582176530 = iter 16 5239588769 := by
  decide +kernel
/-- Cell 8 at j = 3948: u = 419 + 3948*512 = 2021795, B = 1164554002, arrivals 81/173. -/
theorem cell8_arrivals :
    iter 81 1164554002 = 1 ∧ iter 173 10480986017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164554002 ↔ P 10480986017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1164554002 = iter 172 10480986017 := by
  decide +kernel
/-- Cell 9 at j = 3948: u = 675 + 3948*1024 = 4043427, B = 2329014034, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2329014034 = 1 ∧ iter 147 20961126305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2329014034 ↔ P 20961126305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 389486. -/
theorem cell9_meet : iter 49 2329014034 = iter 49 20961126305 := by
  decide +kernel
/-- Cell 10 at j = 3948: u = 163 + 3948*2048 = 8085667, B = 4657344274, arrivals 156/167. -/
theorem cell10_arrivals :
    iter 156 4657344274 = 1 ∧ iter 167 41916098465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4657344274 ↔ P 41916098465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4657344274 ≠ iter k 41916098465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3948: u = 1187 + 3948*4096 = 16172195, B = 9315184402, arrivals 149/130. -/
theorem cell11_arrivals :
    iter 149 9315184402 = 1 ∧ iter 130 83836659617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9315184402 ↔ P 83836659617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9315184402 ≠ iter k 83836659617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3948: u = 7331 + 3948*8192 = 32349347, B = 18633223954, arrivals 85/242. -/
theorem cell12_arrivals :
    iter 85 18633223954 = 1 ∧ iter 242 167699015585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18633223954 ↔ P 167699015585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18633223954 ≠ iter k 167699015585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3948: u = 3235 + 3948*16384 = 64687267, B = 37259865874, arrivals 140/154. -/
theorem cell13_arrivals :
    iter 140 37259865874 = 1 ∧ iter 154 335338792865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37259865874 ↔ P 335338792865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 37259865874 = iter 153 335338792865 := by
  decide +kernel
/-- Cell 14 at j = 3948: u = 11427 + 3948*32768 = 129379491, B = 74522586898, arrivals 160/198. -/
theorem cell14_arrivals :
    iter 160 74522586898 = 1 ∧ iter 198 670703282081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74522586898 ↔ P 670703282081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 74522586898 = iter 197 670703282081 := by
  decide +kernel
/-- Cell 16 at j = 3948: u = 27811 + 3948*131072 = 517500067, B = 298080038674, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 298080038674 = 1 ∧ iter 143 2682720348065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298080038674 ↔ P 2682720348065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 99696971. -/
theorem cell16_meet : iter 48 298080038674 = iter 48 2682720348065 := by
  decide +kernel
/-- Cell 17 at j = 3948: u = 224419 + 3948*262144 = 1035168931, B = 596257304338, arrivals 174/220. -/
theorem cell17_arrivals :
    iter 174 596257304338 = 1 ∧ iter 220 5366315739041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596257304338 ↔ P 5366315739041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 596257304338 = iter 219 5366315739041 := by
  decide +kernel
/-- Cell 18 at j = 3948: u = 93347 + 3948*524288 = 2069982371, B = 1192309845778, arrivals 159/159. -/
theorem cell18_arrivals :
    iter 159 1192309845778 = 1 ∧ iter 159 10730788612001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192309845778 ↔ P 10730788612001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 1505. -/
theorem cell18_meet : iter 131 1192309845778 = iter 131 10730788612001 := by
  decide +kernel
/-- Cell 28 at j = 3948: u = 409824419 + 3948*452984832 = 1788793941155, B = 1030345310105362, arrivals 302/180. -/
theorem cell28_arrivals :
    iter 302 1030345310105362 = 1 ∧ iter 180 9273107790948257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030345310105362 ↔ P 9273107790948257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 301, value 2. -/
theorem cell28_meet : iter 301 1030345310105362 = iter 301 9273107790948257 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3948: [0, 4, 5, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4548178 ≠ iter k 40933601 ∧
    iter k 72780562 ≠ iter k 655025057 ∧
    iter k 145540882 ≠ iter k 1309867937 ∧
    iter k 4657344274 ≠ iter k 41916098465 ∧
    iter k 9315184402 ≠ iter k 83836659617 ∧
    iter k 18633223954 ≠ iter k 167699015585 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3948
