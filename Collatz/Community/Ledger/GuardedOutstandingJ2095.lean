set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2095.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2095, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2095 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2095.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2095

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










/-- Cell 0 at j = 2095: u = 0 + 2095*2 = 4190, B = 2413522, arrivals 153/50. -/
theorem cell0_arrivals :
    iter 153 2413522 = 1 ∧ iter 50 21721697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2413522 ↔ P 21721697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2413522 ≠ iter k 21721697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2095: u = 1 + 2095*4 = 8381, B = 4827538, arrivals 108/211. -/
theorem cell1_arrivals :
    iter 108 4827538 = 1 ∧ iter 211 43447841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4827538 ↔ P 43447841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4827538 ≠ iter k 43447841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2095: u = 7 + 2095*8 = 16767, B = 9657874, arrivals 147/117. -/
theorem cell2_arrivals :
    iter 147 9657874 = 1 ∧ iter 117 86920865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9657874 ↔ P 86920865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9657874 = iter 146 86920865 := by
  decide +kernel
/-- Cell 3 at j = 2095: u = 11 + 2095*16 = 33531, B = 19313938, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 19313938 = 1 ∧ iter 99 173825441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19313938 ↔ P 173825441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 76475. -/
theorem cell3_meet : iter 27 19313938 = iter 27 173825441 := by
  decide +kernel
/-- Cell 4 at j = 2095: u = 19 + 2095*32 = 67059, B = 38626066, arrivals 157/119. -/
theorem cell4_arrivals :
    iter 157 38626066 = 1 ∧ iter 119 347634593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38626066 ↔ P 347634593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 38626066 = iter 156 347634593 := by
  decide +kernel
/-- Cell 5 at j = 2095: u = 3 + 2095*64 = 134083, B = 77231890, arrivals 139/120. -/
theorem cell5_arrivals :
    iter 139 77231890 = 1 ∧ iter 120 695087009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77231890 ↔ P 695087009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77231890 ≠ iter k 695087009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2095: u = 99 + 2095*128 = 268259, B = 154517266, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 154517266 = 1 ∧ iter 86 1390655393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154517266 ↔ P 1390655393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 4894544. -/
theorem cell6_meet : iter 24 154517266 = iter 24 1390655393 := by
  decide +kernel
/-- Cell 7 at j = 2095: u = 35 + 2095*256 = 536355, B = 308940562, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 308940562 = 1 ∧ iter 160 2780465057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308940562 ↔ P 2780465057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 69590117. -/
theorem cell7_meet : iter 18 308940562 = iter 18 2780465057 := by
  decide +kernel
/-- Cell 8 at j = 2095: u = 419 + 2095*512 = 1073059, B = 618082066, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 618082066 = 1 ∧ iter 104 5562738593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618082066 ↔ P 5562738593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 2323046. -/
theorem cell8_meet : iter 35 618082066 = iter 35 5562738593 := by
  decide +kernel
/-- Cell 9 at j = 2095: u = 675 + 2095*1024 = 2145955, B = 1236070162, arrivals 143/124. -/
theorem cell9_arrivals :
    iter 143 1236070162 = 1 ∧ iter 124 11124631457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236070162 ↔ P 11124631457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1236070162 ≠ iter k 11124631457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2095: u = 163 + 2095*2048 = 4290723, B = 2471456530, arrivals 106/163. -/
theorem cell10_arrivals :
    iter 106 2471456530 = 1 ∧ iter 163 22243108769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2471456530 ↔ P 22243108769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2471456530 ≠ iter k 22243108769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2095: u = 1187 + 2095*4096 = 8582307, B = 4943408914, arrivals 145/126. -/
theorem cell11_arrivals :
    iter 145 4943408914 = 1 ∧ iter 126 44490680225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4943408914 ↔ P 44490680225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4943408914 ≠ iter k 44490680225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2095: u = 7331 + 2095*8192 = 17169571, B = 9889672978, arrivals 108/157. -/
theorem cell12_arrivals :
    iter 108 9889672978 = 1 ∧ iter 157 89007056801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9889672978 ↔ P 89007056801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9889672978 ≠ iter k 89007056801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2095: u = 3235 + 2095*16384 = 34327715, B = 19772763922, arrivals 166/166. -/
theorem cell13_arrivals :
    iter 166 19772763922 = 1 ∧ iter 166 177954875297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19772763922 ↔ P 177954875297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 8257268. -/
theorem cell13_meet : iter 35 19772763922 = iter 35 177954875297 := by
  decide +kernel
/-- Cell 14 at j = 2095: u = 11427 + 2095*32768 = 68660387, B = 39548382994, arrivals 167/151. -/
theorem cell14_arrivals :
    iter 167 39548382994 = 1 ∧ iter 151 355935446945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39548382994 ↔ P 355935446945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 39548382994 = iter 166 355935446945 := by
  decide +kernel
/-- Cell 16 at j = 2095: u = 27811 + 2095*131072 = 274623651, B = 158183223058, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 158183223058 = 1 ∧ iter 131 1423649007521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158183223058 ↔ P 1423649007521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 148631861. -/
theorem cell16_meet : iter 37 158183223058 = iter 37 1423649007521 := by
  decide +kernel
/-- Cell 17 at j = 2095: u = 224419 + 2095*262144 = 549416099, B = 316463673106, arrivals 254/170. -/
theorem cell17_arrivals :
    iter 254 316463673106 = 1 ∧ iter 170 2848173057953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316463673106 ↔ P 2848173057953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 316463673106 = iter 253 2848173057953 := by
  decide +kernel
/-- Cell 18 at j = 2095: u = 93347 + 2095*524288 = 1098476707, B = 632722583314, arrivals 133/209. -/
theorem cell18_arrivals :
    iter 133 632722583314 = 1 ∧ iter 209 5694503249825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632722583314 ↔ P 5694503249825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 632722583314 = iter 208 5694503249825 := by
  decide +kernel
/-- Cell 28 at j = 2095: u = 409824419 + 2095*452984832 = 949413047459, B = 546861915336466, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 546861915336466 = 1 ∧ iter 168 4921757238028193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546861915336466 ↔ P 4921757238028193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 144517919573. -/
theorem cell28_meet : iter 42 546861915336466 = iter 42 4921757238028193 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2095: [0, 1, 5, 9, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2413522 ≠ iter k 21721697 ∧
    iter k 4827538 ≠ iter k 43447841 ∧
    iter k 77231890 ≠ iter k 695087009 ∧
    iter k 1236070162 ≠ iter k 11124631457 ∧
    iter k 2471456530 ≠ iter k 22243108769 ∧
    iter k 4943408914 ≠ iter k 44490680225 ∧
    iter k 9889672978 ≠ iter k 89007056801 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2095
