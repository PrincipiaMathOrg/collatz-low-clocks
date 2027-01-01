set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2460.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2460, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2460 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2460.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2460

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










/-- Cell 0 at j = 2460: u = 0 + 2460*2 = 4920, B = 2834002, arrivals 74/153. -/
theorem cell0_arrivals :
    iter 74 2834002 = 1 ∧ iter 153 25506017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2834002 ↔ P 25506017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2834002 ≠ iter k 25506017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2460: u = 1 + 2460*4 = 9841, B = 5668498, arrivals 159/102. -/
theorem cell1_arrivals :
    iter 159 5668498 = 1 ∧ iter 102 51016481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5668498 ↔ P 51016481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5668498 ≠ iter k 51016481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2460: u = 7 + 2460*8 = 19687, B = 11339794, arrivals 95/103. -/
theorem cell2_arrivals :
    iter 95 11339794 = 1 ∧ iter 103 102058145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11339794 ↔ P 102058145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 11339794 = iter 102 102058145 := by
  decide +kernel
/-- Cell 3 at j = 2460: u = 11 + 2460*16 = 39371, B = 22677778, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 22677778 = 1 ∧ iter 161 204100001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22677778 ↔ P 204100001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 2588978. -/
theorem cell3_meet : iter 38 22677778 = iter 38 204100001 := by
  decide +kernel
/-- Cell 4 at j = 2460: u = 19 + 2460*32 = 78739, B = 45353746, arrivals 97/162. -/
theorem cell4_arrivals :
    iter 97 45353746 = 1 ∧ iter 162 408183713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45353746 ↔ P 408183713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45353746 ≠ iter k 408183713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2460: u = 3 + 2460*64 = 157443, B = 90687250, arrivals 163/136. -/
theorem cell5_arrivals :
    iter 163 90687250 = 1 ∧ iter 136 816185249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90687250 ↔ P 816185249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90687250 ≠ iter k 816185249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2460: u = 99 + 2460*128 = 314979, B = 181427986, arrivals 61/137. -/
theorem cell6_arrivals :
    iter 61 181427986 = 1 ∧ iter 137 1632851873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181427986 ↔ P 1632851873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 181427986 = iter 136 1632851873 := by
  decide +kernel
/-- Cell 7 at j = 2460: u = 35 + 2460*256 = 629795, B = 362762002, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 362762002 = 1 ∧ iter 184 3264858017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362762002 ↔ P 3264858017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36317162. -/
theorem cell7_meet : iter 16 362762002 = iter 16 3264858017 := by
  decide +kernel
/-- Cell 8 at j = 2460: u = 419 + 2460*512 = 1259939, B = 725724946, arrivals 109/166. -/
theorem cell8_arrivals :
    iter 109 725724946 = 1 ∧ iter 166 6531524513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725724946 ↔ P 6531524513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 725724946 ≠ iter k 6531524513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2460: u = 675 + 2460*1024 = 2519715, B = 1451355922, arrivals 140/167. -/
theorem cell9_arrivals :
    iter 140 1451355922 = 1 ∧ iter 167 13062203297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1451355922 ↔ P 13062203297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1451355922 ≠ iter k 13062203297 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2460: u = 163 + 2460*2048 = 5038243, B = 2902028050, arrivals 111/271. -/
theorem cell10_arrivals :
    iter 111 2902028050 = 1 ∧ iter 271 26118252449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2902028050 ↔ P 26118252449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 270, value 2. -/
theorem cell10_meet : iter 270 2902028050 = iter 270 26118252449 := by
  decide +kernel
/-- Cell 11 at j = 2460: u = 1187 + 2460*4096 = 10077347, B = 5804551954, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 5804551954 = 1 ∧ iter 112 52240967585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5804551954 ↔ P 52240967585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 34475069. -/
theorem cell11_meet : iter 28 5804551954 = iter 28 52240967585 := by
  decide +kernel
/-- Cell 12 at j = 2460: u = 7331 + 2460*8192 = 20159651, B = 11611959058, arrivals 105/165. -/
theorem cell12_arrivals :
    iter 105 11611959058 = 1 ∧ iter 165 104507631521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11611959058 ↔ P 104507631521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 11611959058 = iter 164 104507631521 := by
  decide +kernel
/-- Cell 13 at j = 2460: u = 3235 + 2460*16384 = 40307875, B = 23217336082, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 23217336082 = 1 ∧ iter 144 208956024737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23217336082 ↔ P 208956024737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 133130. -/
theorem cell13_meet : iter 103 23217336082 = iter 103 208956024737 := by
  decide +kernel
/-- Cell 14 at j = 2460: u = 11427 + 2460*32768 = 80620707, B = 46437527314, arrivals 164/115. -/
theorem cell14_arrivals :
    iter 164 46437527314 = 1 ∧ iter 115 417937745825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46437527314 ↔ P 417937745825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46437527314 ≠ iter k 417937745825 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2460: u = 27811 + 2460*131072 = 322464931, B = 185739800338, arrivals 204/174. -/
theorem cell16_arrivals :
    iter 204 185739800338 = 1 ∧ iter 174 1671658203041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185739800338 ↔ P 1671658203041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 185739800338 = iter 203 1671658203041 := by
  decide +kernel
/-- Cell 17 at j = 2460: u = 224419 + 2460*262144 = 645098659, B = 371576827666, arrivals 118/148. -/
theorem cell17_arrivals :
    iter 118 371576827666 = 1 ∧ iter 148 3344191448993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371576827666 ↔ P 3344191448993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 147, value 2. -/
theorem cell17_meet : iter 147 371576827666 = iter 147 3344191448993 := by
  decide +kernel
/-- Cell 18 at j = 2460: u = 93347 + 2460*524288 = 1289841827, B = 742948892434, arrivals 241/271. -/
theorem cell18_arrivals :
    iter 241 742948892434 = 1 ∧ iter 271 6686540031905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742948892434 ↔ P 6686540031905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 270, value 2. -/
theorem cell18_meet : iter 270 742948892434 = iter 270 6686540031905 := by
  decide +kernel
/-- Cell 28 at j = 2460: u = 409824419 + 2460*452984832 = 1114752511139, B = 642097446416146, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 642097446416146 = 1 ∧ iter 176 5778877017745313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642097446416146 ↔ P 5778877017745313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 127264193003. -/
theorem cell28_meet : iter 44 642097446416146 = iter 44 5778877017745313 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2460: [0, 1, 4, 5, 8, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2834002 ≠ iter k 25506017 ∧
    iter k 5668498 ≠ iter k 51016481 ∧
    iter k 45353746 ≠ iter k 408183713 ∧
    iter k 90687250 ≠ iter k 816185249 ∧
    iter k 725724946 ≠ iter k 6531524513 ∧
    iter k 1451355922 ≠ iter k 13062203297 ∧
    iter k 46437527314 ≠ iter k 417937745825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2460
