set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1416.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1416, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1416 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1416.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1416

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










/-- Cell 0 at j = 1416: u = 0 + 1416*2 = 2832, B = 1631314, arrivals 127/119. -/
theorem cell0_arrivals :
    iter 127 1631314 = 1 ∧ iter 119 14681825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1631314 ↔ P 14681825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1631314 = iter 126 14681825 := by
  decide +kernel
/-- Cell 1 at j = 1416: u = 1 + 1416*4 = 5665, B = 3263122, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 3263122 = 1 ∧ iter 136 29368097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3263122 ↔ P 29368097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 137819. -/
theorem cell1_meet : iter 22 3263122 = iter 22 29368097 := by
  decide +kernel
/-- Cell 2 at j = 1416: u = 7 + 1416*8 = 11335, B = 6529042, arrivals 137/156. -/
theorem cell2_arrivals :
    iter 137 6529042 = 1 ∧ iter 156 58761377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6529042 ↔ P 58761377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6529042 ≠ iter k 58761377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1416: u = 11 + 1416*16 = 22667, B = 13056274, arrivals 100/138. -/
theorem cell3_arrivals :
    iter 100 13056274 = 1 ∧ iter 138 117506465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13056274 ↔ P 117506465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 13056274 = iter 137 117506465 := by
  decide +kernel
/-- Cell 4 at j = 1416: u = 19 + 1416*32 = 45331, B = 26110738, arrivals 185/120. -/
theorem cell4_arrivals :
    iter 185 26110738 = 1 ∧ iter 120 234996641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26110738 ↔ P 234996641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26110738 ≠ iter k 234996641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1416: u = 3 + 1416*64 = 90627, B = 52201234, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 52201234 = 1 ∧ iter 124 469811105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52201234 ↔ P 469811105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 2354366. -/
theorem cell5_meet : iter 33 52201234 = iter 33 469811105 := by
  decide +kernel
/-- Cell 6 at j = 1416: u = 99 + 1416*128 = 181347, B = 104455954, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 104455954 = 1 ∧ iter 141 940103585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104455954 ↔ P 940103585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 4411712. -/
theorem cell6_meet : iter 22 104455954 = iter 22 940103585 := by
  decide +kernel
/-- Cell 7 at j = 1416: u = 35 + 1416*256 = 362531, B = 208817938, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 208817938 = 1 ∧ iter 104 1879361441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208817938 ↔ P 1879361441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20905373. -/
theorem cell7_meet : iter 16 208817938 = iter 16 1879361441 := by
  decide +kernel
/-- Cell 8 at j = 1416: u = 419 + 1416*512 = 725411, B = 417836818, arrivals 189/189. -/
theorem cell8_arrivals :
    iter 189 417836818 = 1 ∧ iter 189 3760531361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417836818 ↔ P 3760531361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 31373147. -/
theorem cell8_meet : iter 18 417836818 = iter 18 3760531361 := by
  decide +kernel
/-- Cell 9 at j = 1416: u = 675 + 1416*1024 = 1450659, B = 835579666, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 835579666 = 1 ∧ iter 90 7520216993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835579666 ↔ P 7520216993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 17645411. -/
theorem cell9_meet : iter 23 835579666 = iter 23 7520216993 := by
  decide +kernel
/-- Cell 10 at j = 1416: u = 163 + 1416*2048 = 2900131, B = 1670475538, arrivals 145/137. -/
theorem cell10_arrivals :
    iter 145 1670475538 = 1 ∧ iter 137 15034279841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1670475538 ↔ P 15034279841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 1670475538 = iter 144 15034279841 := by
  decide +kernel
/-- Cell 11 at j = 1416: u = 1187 + 1416*4096 = 5801123, B = 3341446930, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 3341446930 = 1 ∧ iter 138 30073022369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3341446930 ↔ P 30073022369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 18650. -/
theorem cell11_meet : iter 65 3341446930 = iter 65 30073022369 := by
  decide +kernel
/-- Cell 12 at j = 1416: u = 7331 + 1416*8192 = 11607203, B = 6685749010, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 6685749010 = 1 ∧ iter 128 60171741089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6685749010 ↔ P 60171741089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 48, value 745382. -/
theorem cell12_meet : iter 48 6685749010 = iter 48 60171741089 := by
  decide +kernel
/-- Cell 13 at j = 1416: u = 3235 + 1416*16384 = 23202979, B = 13364915986, arrivals 270/132. -/
theorem cell13_arrivals :
    iter 270 13364915986 = 1 ∧ iter 132 120284243873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13364915986 ↔ P 120284243873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 269, value 2. -/
theorem cell13_meet : iter 269 13364915986 = iter 269 120284243873 := by
  decide +kernel
/-- Cell 14 at j = 1416: u = 11427 + 1416*32768 = 46410915, B = 26732687122, arrivals 187/141. -/
theorem cell14_arrivals :
    iter 187 26732687122 = 1 ∧ iter 141 240594184097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26732687122 ↔ P 240594184097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 26732687122 = iter 186 240594184097 := by
  decide +kernel
/-- Cell 16 at j = 1416: u = 27811 + 1416*131072 = 185625763, B = 106920439570, arrivals 113/170. -/
theorem cell16_arrivals :
    iter 113 106920439570 = 1 ∧ iter 170 962283956129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106920439570 ↔ P 962283956129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 106920439570 ≠ iter k 962283956129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1416: u = 224419 + 1416*262144 = 371420323, B = 213938106130, arrivals 190/114. -/
theorem cell17_arrivals :
    iter 190 213938106130 = 1 ∧ iter 114 1925442955169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213938106130 ↔ P 1925442955169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 213938106130 = iter 189 1925442955169 := by
  decide +kernel
/-- Cell 18 at j = 1416: u = 93347 + 1416*524288 = 742485155, B = 427671449362, arrivals 137/172. -/
theorem cell18_arrivals :
    iter 137 427671449362 = 1 ∧ iter 172 3849043044257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427671449362 ↔ P 3849043044257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 427671449362 ≠ iter k 3849043044257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1416: u = 409824419 + 1416*452984832 = 641836346531, B = 369697735601938, arrivals 223/139. -/
theorem cell28_arrivals :
    iter 223 369697735601938 = 1 ∧ iter 139 3327279620417441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369697735601938 ↔ P 3327279620417441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 2. -/
theorem cell28_meet : iter 222 369697735601938 = iter 222 3327279620417441 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1416: [2, 4, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6529042 ≠ iter k 58761377 ∧
    iter k 26110738 ≠ iter k 234996641 ∧
    iter k 106920439570 ≠ iter k 962283956129 ∧
    iter k 427671449362 ≠ iter k 3849043044257 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1416
