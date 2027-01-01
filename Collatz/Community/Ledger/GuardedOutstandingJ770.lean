set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 770.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 770, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 770 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 770.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ770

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










/-- Cell 0 at j = 770: u = 0 + 770*2 = 1540, B = 887122, arrivals 80/96. -/
theorem cell0_arrivals :
    iter 80 887122 = 1 ∧ iter 96 7984097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887122 ↔ P 7984097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 887122 = iter 95 7984097 := by
  decide +kernel
/-- Cell 1 at j = 770: u = 1 + 770*4 = 3081, B = 1774738, arrivals 67/67. -/
theorem cell1_arrivals :
    iter 67 1774738 = 1 ∧ iter 67 15972641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1774738 ↔ P 15972641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 24986. -/
theorem cell1_meet : iter 22 1774738 = iter 22 15972641 := by
  decide +kernel
/-- Cell 2 at j = 770: u = 7 + 770*8 = 6167, B = 3552274, arrivals 98/125. -/
theorem cell2_arrivals :
    iter 98 3552274 = 1 ∧ iter 125 31970465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3552274 ↔ P 31970465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3552274 ≠ iter k 31970465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 770: u = 11 + 770*16 = 12331, B = 7102738, arrivals 83/107. -/
theorem cell3_arrivals :
    iter 83 7102738 = 1 ∧ iter 107 63924641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7102738 ↔ P 63924641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 106, value 2. -/
theorem cell3_meet : iter 106 7102738 = iter 106 63924641 := by
  decide +kernel
/-- Cell 4 at j = 770: u = 19 + 770*32 = 24659, B = 14203666, arrivals 84/146. -/
theorem cell4_arrivals :
    iter 84 14203666 = 1 ∧ iter 146 127832993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14203666 ↔ P 127832993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 14203666 = iter 145 127832993 := by
  decide +kernel
/-- Cell 5 at j = 770: u = 3 + 770*64 = 49283, B = 28387090, arrivals 169/101. -/
theorem cell5_arrivals :
    iter 169 28387090 = 1 ∧ iter 101 255483809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28387090 ↔ P 255483809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 28387090 = iter 168 255483809 := by
  decide +kernel
/-- Cell 6 at j = 770: u = 99 + 770*128 = 98659, B = 56827666, arrivals 129/156. -/
theorem cell6_arrivals :
    iter 129 56827666 = 1 ∧ iter 156 511448993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56827666 ↔ P 511448993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 56827666 ≠ iter k 511448993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 770: u = 35 + 770*256 = 197155, B = 113561362, arrivals 149/73. -/
theorem cell7_arrivals :
    iter 149 113561362 = 1 ∧ iter 73 1022052257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113561362 ↔ P 1022052257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 113561362 = iter 148 1022052257 := by
  decide +kernel
/-- Cell 8 at j = 770: u = 419 + 770*512 = 394659, B = 227323666, arrivals 188/88. -/
theorem cell8_arrivals :
    iter 188 227323666 = 1 ∧ iter 88 2045912993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227323666 ↔ P 2045912993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 187, value 2. -/
theorem cell8_meet : iter 187 227323666 = iter 187 2045912993 := by
  decide +kernel
/-- Cell 9 at j = 770: u = 675 + 770*1024 = 789155, B = 454553362, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 454553362 = 1 ∧ iter 159 4090980257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454553362 ↔ P 4090980257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 11. -/
theorem cell9_meet : iter 149 454553362 = iter 149 4090980257 := by
  decide +kernel
/-- Cell 10 at j = 770: u = 163 + 770*2048 = 1577123, B = 908422930, arrivals 106/106. -/
theorem cell10_arrivals :
    iter 106 908422930 = 1 ∧ iter 106 8175806369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908422930 ↔ P 8175806369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 17111. -/
theorem cell10_meet : iter 68 908422930 = iter 68 8175806369 := by
  decide +kernel
/-- Cell 11 at j = 770: u = 1187 + 770*4096 = 3155107, B = 1817341714, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 1817341714 = 1 ∧ iter 123 16356075425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1817341714 ↔ P 16356075425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 12967148. -/
theorem cell11_meet : iter 42 1817341714 = iter 42 16356075425 := by
  decide +kernel
/-- Cell 12 at j = 770: u = 7331 + 770*8192 = 6315171, B = 3637538578, arrivals 135/162. -/
theorem cell12_arrivals :
    iter 135 3637538578 = 1 ∧ iter 162 32737847201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3637538578 ↔ P 32737847201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3637538578 ≠ iter k 32737847201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 770: u = 3235 + 770*16384 = 12618915, B = 7268495122, arrivals 109/163. -/
theorem cell13_arrivals :
    iter 109 7268495122 = 1 ∧ iter 163 65416456097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7268495122 ↔ P 65416456097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 7268495122 = iter 162 65416456097 := by
  decide +kernel
/-- Cell 14 at j = 770: u = 11427 + 770*32768 = 25242787, B = 14539845394, arrivals 145/126. -/
theorem cell14_arrivals :
    iter 145 14539845394 = 1 ∧ iter 126 130858608545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14539845394 ↔ P 130858608545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14539845394 ≠ iter k 130858608545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 770: u = 27811 + 770*131072 = 100953251, B = 58149072658, arrivals 112/112. -/
theorem cell16_arrivals :
    iter 112 58149072658 = 1 ∧ iter 112 523341653921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58149072658 ↔ P 523341653921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 86341430. -/
theorem cell16_meet : iter 30 58149072658 = iter 30 523341653921 := by
  decide +kernel
/-- Cell 17 at j = 770: u = 224419 + 770*262144 = 202075299, B = 116395372306, arrivals 205/132. -/
theorem cell17_arrivals :
    iter 205 116395372306 = 1 ∧ iter 132 1047558350753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116395372306 ↔ P 1047558350753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 116395372306 ≠ iter k 1047558350753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 770: u = 93347 + 770*524288 = 403795107, B = 232585981714, arrivals 198/198. -/
theorem cell18_arrivals :
    iter 198 232585981714 = 1 ∧ iter 198 2093273835425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232585981714 ↔ P 2093273835425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 62303537. -/
theorem cell18_meet : iter 61 232585981714 = iter 61 2093273835425 := by
  decide +kernel
/-- Cell 28 at j = 770: u = 409824419 + 770*452984832 = 349208145059, B = 201143891554066, arrivals 173/173. -/
theorem cell28_arrivals :
    iter 173 201143891554066 = 1 ∧ iter 173 1810295023986593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201143891554066 ↔ P 1810295023986593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 39866869397. -/
theorem cell28_meet : iter 44 201143891554066 = iter 44 1810295023986593 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 770: [2, 6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3552274 ≠ iter k 31970465 ∧
    iter k 56827666 ≠ iter k 511448993 ∧
    iter k 3637538578 ≠ iter k 32737847201 ∧
    iter k 14539845394 ≠ iter k 130858608545 ∧
    iter k 116395372306 ≠ iter k 1047558350753 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ770
