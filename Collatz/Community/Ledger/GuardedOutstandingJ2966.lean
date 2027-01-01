set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2966.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2966, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2966 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2966.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2966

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










/-- Cell 0 at j = 2966: u = 0 + 2966*2 = 5932, B = 3416914, arrivals 55/155. -/
theorem cell0_arrivals :
    iter 55 3416914 = 1 ∧ iter 155 30752225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3416914 ↔ P 30752225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3416914 = iter 154 30752225 := by
  decide +kernel
/-- Cell 1 at j = 2966: u = 1 + 2966*4 = 11865, B = 6834322, arrivals 164/118. -/
theorem cell1_arrivals :
    iter 164 6834322 = 1 ∧ iter 118 61508897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6834322 ↔ P 61508897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6834322 = iter 163 61508897 := by
  decide +kernel
/-- Cell 2 at j = 2966: u = 7 + 2966*8 = 23735, B = 13671442, arrivals 119/127. -/
theorem cell2_arrivals :
    iter 119 13671442 = 1 ∧ iter 127 123042977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13671442 ↔ P 123042977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13671442 = iter 126 123042977 := by
  decide +kernel
/-- Cell 3 at j = 2966: u = 11 + 2966*16 = 47467, B = 27341074, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 27341074 = 1 ∧ iter 142 246069665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27341074 ↔ P 246069665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 227. -/
theorem cell3_meet : iter 131 27341074 = iter 131 246069665 := by
  decide +kernel
/-- Cell 4 at j = 2966: u = 19 + 2966*32 = 94931, B = 54680338, arrivals 75/175. -/
theorem cell4_arrivals :
    iter 75 54680338 = 1 ∧ iter 175 492123041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54680338 ↔ P 492123041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 54680338 = iter 174 492123041 := by
  decide +kernel
/-- Cell 5 at j = 2966: u = 3 + 2966*64 = 189827, B = 109340434, arrivals 92/130. -/
theorem cell5_arrivals :
    iter 92 109340434 = 1 ∧ iter 130 984063905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109340434 ↔ P 984063905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 109340434 = iter 129 984063905 := by
  decide +kernel
/-- Cell 6 at j = 2966: u = 99 + 2966*128 = 379747, B = 218734354, arrivals 145/131. -/
theorem cell6_arrivals :
    iter 145 218734354 = 1 ∧ iter 131 1968609185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218734354 ↔ P 1968609185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 218734354 = iter 144 1968609185 := by
  decide +kernel
/-- Cell 7 at j = 2966: u = 35 + 2966*256 = 759331, B = 437374738, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 437374738 = 1 ∧ iter 94 3936372641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437374738 ↔ P 3936372641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 39, value 308225. -/
theorem cell7_meet : iter 39 437374738 = iter 39 3936372641 := by
  decide +kernel
/-- Cell 8 at j = 2966: u = 419 + 2966*512 = 1519011, B = 874950418, arrivals 274/274. -/
theorem cell8_arrivals :
    iter 274 874950418 = 1 ∧ iter 274 7874553761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874950418 ↔ P 7874553761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 14798153. -/
theorem cell8_meet : iter 36 874950418 = iter 36 7874553761 := by
  decide +kernel
/-- Cell 9 at j = 2966: u = 675 + 2966*1024 = 3037859, B = 1749806866, arrivals 199/172. -/
theorem cell9_arrivals :
    iter 199 1749806866 = 1 ∧ iter 172 15748261793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1749806866 ↔ P 15748261793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1749806866 ≠ iter k 15748261793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2966: u = 163 + 2966*2048 = 6074531, B = 3498929938, arrivals 65/135. -/
theorem cell10_arrivals :
    iter 65 3498929938 = 1 ∧ iter 135 31490369441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3498929938 ↔ P 31490369441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3498929938 = iter 134 31490369441 := by
  decide +kernel
/-- Cell 11 at j = 2966: u = 1187 + 2966*4096 = 12149923, B = 6998355730, arrivals 258/174. -/
theorem cell11_arrivals :
    iter 258 6998355730 = 1 ∧ iter 174 62985201569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6998355730 ↔ P 62985201569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 257, value 2. -/
theorem cell11_meet : iter 257 6998355730 = iter 257 62985201569 := by
  decide +kernel
/-- Cell 12 at j = 2966: u = 7331 + 2966*8192 = 24304803, B = 13999566610, arrivals 102/240. -/
theorem cell12_arrivals :
    iter 102 13999566610 = 1 ∧ iter 240 125996099489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13999566610 ↔ P 125996099489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 13999566610 = iter 239 125996099489 := by
  decide +kernel
/-- Cell 13 at j = 2966: u = 3235 + 2966*16384 = 48598179, B = 27992551186, arrivals 141/279. -/
theorem cell13_arrivals :
    iter 141 27992551186 = 1 ∧ iter 279 251932960673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27992551186 ↔ P 251932960673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 278, value 2. -/
theorem cell13_meet : iter 278 27992551186 = iter 278 251932960673 := by
  decide +kernel
/-- Cell 14 at j = 2966: u = 11427 + 2966*32768 = 97201315, B = 55987957522, arrivals 177/153. -/
theorem cell14_arrivals :
    iter 177 55987957522 = 1 ∧ iter 153 503891617697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55987957522 ↔ P 503891617697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 55987957522 = iter 176 503891617697 := by
  decide +kernel
/-- Cell 16 at j = 2966: u = 27811 + 2966*131072 = 388787363, B = 223941521170, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 223941521170 = 1 ∧ iter 144 2015473690529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223941521170 ↔ P 2015473690529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 70139855. -/
theorem cell16_meet : iter 37 223941521170 = iter 37 2015473690529 := by
  decide +kernel
/-- Cell 17 at j = 2966: u = 224419 + 2966*262144 = 777743523, B = 447980269330, arrivals 123/283. -/
theorem cell17_arrivals :
    iter 123 447980269330 = 1 ∧ iter 283 4031822423969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447980269330 ↔ P 4031822423969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 282, value 2. -/
theorem cell17_meet : iter 282 447980269330 = iter 282 4031822423969 := by
  decide +kernel
/-- Cell 18 at j = 2966: u = 93347 + 2966*524288 = 1555131555, B = 895755775762, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 895755775762 = 1 ∧ iter 189 8061801981857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895755775762 ↔ P 8061801981857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 399463793. -/
theorem cell18_meet : iter 46 895755775762 = iter 46 8061801981857 := by
  decide +kernel
/-- Cell 28 at j = 2966: u = 409824419 + 2966*452984832 = 1343962836131, B = 774122593611538, arrivals 213/178. -/
theorem cell28_arrivals :
    iter 213 774122593611538 = 1 ∧ iter 178 6967103342503841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774122593611538 ↔ P 6967103342503841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 774122593611538 ≠ iter k 6967103342503841 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 2966: [9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1749806866 ≠ iter k 15748261793 ∧
    iter k 774122593611538 ≠ iter k 6967103342503841 :=
  ⟨cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2966
