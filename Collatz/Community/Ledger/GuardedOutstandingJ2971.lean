set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2971.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2971, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2971 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2971.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2971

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










/-- Cell 0 at j = 2971: u = 0 + 2971*2 = 5942, B = 3422674, arrivals 117/106. -/
theorem cell0_arrivals :
    iter 117 3422674 = 1 ∧ iter 106 30804065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3422674 ↔ P 30804065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3422674 ≠ iter k 30804065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2971: u = 1 + 2971*4 = 11885, B = 6845842, arrivals 172/56. -/
theorem cell1_arrivals :
    iter 172 6845842 = 1 ∧ iter 56 61612577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6845842 ↔ P 61612577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 6845842 = iter 171 61612577 := by
  decide +kernel
/-- Cell 2 at j = 2971: u = 7 + 2971*8 = 23775, B = 13694482, arrivals 57/146. -/
theorem cell2_arrivals :
    iter 57 13694482 = 1 ∧ iter 146 123250337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13694482 ↔ P 123250337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13694482 ≠ iter k 123250337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2971: u = 11 + 2971*16 = 47547, B = 27387154, arrivals 174/239. -/
theorem cell3_arrivals :
    iter 174 27387154 = 1 ∧ iter 239 246484385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27387154 ↔ P 246484385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27387154 ≠ iter k 246484385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2971: u = 19 + 2971*32 = 95091, B = 54772498, arrivals 213/113. -/
theorem cell4_arrivals :
    iter 213 54772498 = 1 ∧ iter 113 492952481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54772498 ↔ P 492952481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 212, value 2. -/
theorem cell4_meet : iter 212 54772498 = iter 212 492952481 := by
  decide +kernel
/-- Cell 5 at j = 2971: u = 3 + 2971*64 = 190147, B = 109524754, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 109524754 = 1 ∧ iter 149 985722785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109524754 ↔ P 985722785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 139088. -/
theorem cell5_meet : iter 54 109524754 = iter 54 985722785 := by
  decide +kernel
/-- Cell 6 at j = 2971: u = 99 + 2971*128 = 380387, B = 219102994, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 219102994 = 1 ∧ iter 115 1971926945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219102994 ↔ P 1971926945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 5276306. -/
theorem cell6_meet : iter 45 219102994 = iter 45 1971926945 := by
  decide +kernel
/-- Cell 7 at j = 2971: u = 35 + 2971*256 = 760611, B = 438112018, arrivals 254/113. -/
theorem cell7_arrivals :
    iter 254 438112018 = 1 ∧ iter 113 3943008161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438112018 ↔ P 3943008161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 438112018 ≠ iter k 3943008161 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2971: u = 419 + 2971*512 = 1521571, B = 876424978, arrivals 152/179. -/
theorem cell8_arrivals :
    iter 152 876424978 = 1 ∧ iter 179 7887824801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876424978 ↔ P 7887824801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 876424978 ≠ iter k 7887824801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2971: u = 675 + 2971*1024 = 3042979, B = 1752755986, arrivals 180/134. -/
theorem cell9_arrivals :
    iter 180 1752755986 = 1 ∧ iter 134 15774803873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1752755986 ↔ P 15774803873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1752755986 = iter 179 15774803873 := by
  decide +kernel
/-- Cell 10 at j = 2971: u = 163 + 2971*2048 = 6084771, B = 3504828178, arrivals 119/192. -/
theorem cell10_arrivals :
    iter 119 3504828178 = 1 ∧ iter 192 31543453601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3504828178 ↔ P 31543453601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3504828178 ≠ iter k 31543453601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2971: u = 1187 + 2971*4096 = 12170403, B = 7010152210, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 7010152210 = 1 ∧ iter 120 63091369889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7010152210 ↔ P 63091369889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 103, value 497. -/
theorem cell11_meet : iter 103 7010152210 = iter 103 63091369889 := by
  decide +kernel
/-- Cell 12 at j = 2971: u = 7331 + 2971*8192 = 24345763, B = 14023159570, arrivals 221/183. -/
theorem cell12_arrivals :
    iter 221 14023159570 = 1 ∧ iter 183 126208436129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14023159570 ↔ P 126208436129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14023159570 = iter 220 126208436129 := by
  decide +kernel
/-- Cell 13 at j = 2971: u = 3235 + 2971*16384 = 48680099, B = 28039737106, arrivals 268/138. -/
theorem cell13_arrivals :
    iter 268 28039737106 = 1 ∧ iter 138 252357633953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28039737106 ↔ P 252357633953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 28039737106 = iter 267 252357633953 := by
  decide +kernel
/-- Cell 14 at j = 2971: u = 11427 + 2971*32768 = 97365155, B = 56082329362, arrivals 196/288. -/
theorem cell14_arrivals :
    iter 196 56082329362 = 1 ∧ iter 288 504740964257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56082329362 ↔ P 504740964257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 287, value 2. -/
theorem cell14_meet : iter 287 56082329362 = iter 287 504740964257 := by
  decide +kernel
/-- Cell 16 at j = 2971: u = 27811 + 2971*131072 = 389442723, B = 224319008530, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 224319008530 = 1 ∧ iter 179 2018871076769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224319008530 ↔ P 2018871076769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 444100493. -/
theorem cell16_meet : iter 28 224319008530 = iter 28 2018871076769 := by
  decide +kernel
/-- Cell 17 at j = 2971: u = 224419 + 2971*262144 = 779054243, B = 448735244050, arrivals 188/156. -/
theorem cell17_arrivals :
    iter 188 448735244050 = 1 ∧ iter 156 4038617196449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448735244050 ↔ P 4038617196449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 448735244050 = iter 187 4038617196449 := by
  decide +kernel
/-- Cell 18 at j = 2971: u = 93347 + 2971*524288 = 1557752995, B = 897265725202, arrivals 127/200. -/
theorem cell18_arrivals :
    iter 127 897265725202 = 1 ∧ iter 200 8075391526817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897265725202 ↔ P 8075391526817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 897265725202 ≠ iter k 8075391526817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2971: u = 409824419 + 2971*452984832 = 1346227760291, B = 775427189927698, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 775427189927698 = 1 ∧ iter 232 6978844709349281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775427189927698 ↔ P 6978844709349281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 87630234974. -/
theorem cell28_meet : iter 67 775427189927698 = iter 67 6978844709349281 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2971: [0, 2, 3, 7, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3422674 ≠ iter k 30804065 ∧
    iter k 13694482 ≠ iter k 123250337 ∧
    iter k 27387154 ≠ iter k 246484385 ∧
    iter k 438112018 ≠ iter k 3943008161 ∧
    iter k 876424978 ≠ iter k 7887824801 ∧
    iter k 3504828178 ≠ iter k 31543453601 ∧
    iter k 897265725202 ≠ iter k 8075391526817 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2971
