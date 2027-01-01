set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2612.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2612, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2612 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2612.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2612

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










/-- Cell 0 at j = 2612: u = 0 + 2612*2 = 5224, B = 3009106, arrivals 101/109. -/
theorem cell0_arrivals :
    iter 101 3009106 = 1 ∧ iter 109 27081953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3009106 ↔ P 27081953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3009106 = iter 108 27081953 := by
  decide +kernel
/-- Cell 1 at j = 2612: u = 1 + 2612*4 = 10449, B = 6018706, arrivals 78/94. -/
theorem cell1_arrivals :
    iter 78 6018706 = 1 ∧ iter 94 54168353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6018706 ↔ P 54168353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 6018706 = iter 93 54168353 := by
  decide +kernel
/-- Cell 2 at j = 2612: u = 7 + 2612*8 = 20903, B = 12040210, arrivals 103/198. -/
theorem cell2_arrivals :
    iter 103 12040210 = 1 ∧ iter 198 108361889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12040210 ↔ P 108361889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12040210 ≠ iter k 108361889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2612: u = 11 + 2612*16 = 41803, B = 24078610, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 24078610 = 1 ∧ iter 96 216707489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24078610 ↔ P 216707489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 6041. -/
theorem cell3_meet : iter 50 24078610 = iter 50 216707489 := by
  decide +kernel
/-- Cell 4 at j = 2612: u = 19 + 2612*32 = 83603, B = 48155410, arrivals 105/189. -/
theorem cell4_arrivals :
    iter 105 48155410 = 1 ∧ iter 189 433398689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48155410 ↔ P 433398689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 48155410 = iter 188 433398689 := by
  decide +kernel
/-- Cell 5 at j = 2612: u = 3 + 2612*64 = 167171, B = 96290578, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 96290578 = 1 ∧ iter 163 866615201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96290578 ↔ P 866615201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 619049. -/
theorem cell5_meet : iter 58 96290578 = iter 58 866615201 := by
  decide +kernel
/-- Cell 6 at j = 2612: u = 99 + 2612*128 = 334435, B = 192634642, arrivals 83/237. -/
theorem cell6_arrivals :
    iter 83 192634642 = 1 ∧ iter 237 1733711777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192634642 ↔ P 1733711777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 236, value 2. -/
theorem cell6_meet : iter 236 192634642 = iter 236 1733711777 := by
  decide +kernel
/-- Cell 7 at j = 2612: u = 35 + 2612*256 = 668707, B = 385175314, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 385175314 = 1 ∧ iter 127 3466577825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385175314 ↔ P 3466577825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38561024. -/
theorem cell7_meet : iter 16 385175314 = iter 16 3466577825 := by
  decide +kernel
/-- Cell 8 at j = 2612: u = 419 + 2612*512 = 1337763, B = 770551570, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 770551570 = 1 ∧ iter 117 6934964129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770551570 ↔ P 6934964129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 173. -/
theorem cell8_meet : iter 95 770551570 = iter 95 6934964129 := by
  decide +kernel
/-- Cell 9 at j = 2612: u = 675 + 2612*1024 = 2675363, B = 1541009170, arrivals 110/118. -/
theorem cell9_arrivals :
    iter 110 1541009170 = 1 ∧ iter 118 13869082529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1541009170 ↔ P 13869082529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 2. -/
theorem cell9_meet : iter 117 1541009170 = iter 117 13869082529 := by
  decide +kernel
/-- Cell 10 at j = 2612: u = 163 + 2612*2048 = 5349539, B = 3081334546, arrivals 260/119. -/
theorem cell10_arrivals :
    iter 260 3081334546 = 1 ∧ iter 119 27732010913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3081334546 ↔ P 27732010913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3081334546 ≠ iter k 27732010913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2612: u = 1187 + 2612*4096 = 10699939, B = 6163164946, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6163164946 = 1 ∧ iter 158 55468484513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6163164946 ↔ P 55468484513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 65075528. -/
theorem cell11_meet : iter 24 6163164946 = iter 24 55468484513 := by
  decide +kernel
/-- Cell 12 at j = 2612: u = 7331 + 2612*8192 = 21404835, B = 12329185042, arrivals 105/208. -/
theorem cell12_arrivals :
    iter 105 12329185042 = 1 ∧ iter 208 110962665377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12329185042 ↔ P 110962665377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12329185042 ≠ iter k 110962665377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2612: u = 3235 + 2612*16384 = 42798243, B = 24651788050, arrivals 114/206. -/
theorem cell13_arrivals :
    iter 114 24651788050 = 1 ∧ iter 206 221866092449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24651788050 ↔ P 221866092449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 24651788050 = iter 205 221866092449 := by
  decide +kernel
/-- Cell 14 at j = 2612: u = 11427 + 2612*32768 = 85601443, B = 49306431250, arrivals 91/218. -/
theorem cell14_arrivals :
    iter 91 49306431250 = 1 ∧ iter 218 443757881249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49306431250 ↔ P 443757881249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49306431250 ≠ iter k 443757881249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2612: u = 27811 + 2612*131072 = 342387875, B = 197215416082, arrivals 174/117. -/
theorem cell16_arrivals :
    iter 174 197215416082 = 1 ∧ iter 117 1774938744737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197215416082 ↔ P 1774938744737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 197215416082 ≠ iter k 1774938744737 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2612: u = 224419 + 2612*262144 = 684944547, B = 394528059154, arrivals 164/248. -/
theorem cell17_arrivals :
    iter 164 394528059154 = 1 ∧ iter 248 3550752532385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394528059154 ↔ P 3550752532385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 394528059154 = iter 247 3550752532385 := by
  decide +kernel
/-- Cell 18 at j = 2612: u = 93347 + 2612*524288 = 1369533603, B = 788851355410, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 788851355410 = 1 ∧ iter 165 7099662198689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788851355410 ↔ P 7099662198689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 104, value 83765. -/
theorem cell18_meet : iter 104 788851355410 = iter 104 7099662198689 := by
  decide +kernel
/-- Cell 28 at j = 2612: u = 409824419 + 2612*452984832 = 1183606205603, B = 681757174427410, arrivals 254/170. -/
theorem cell28_arrivals :
    iter 254 681757174427410 = 1 ∧ iter 170 6135814569846689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681757174427410 ↔ P 6135814569846689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 681757174427410 = iter 253 6135814569846689 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2612: [2, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12040210 ≠ iter k 108361889 ∧
    iter k 3081334546 ≠ iter k 27732010913 ∧
    iter k 12329185042 ≠ iter k 110962665377 ∧
    iter k 49306431250 ≠ iter k 443757881249 ∧
    iter k 197215416082 ≠ iter k 1774938744737 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2612
