set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 822.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 822, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 822 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 822.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ822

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










/-- Cell 0 at j = 822: u = 0 + 822*2 = 1644, B = 947026, arrivals 150/69. -/
theorem cell0_arrivals :
    iter 150 947026 = 1 ∧ iter 69 8523233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947026 ↔ P 8523233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 947026 ≠ iter k 8523233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 822: u = 1 + 822*4 = 3289, B = 1894546, arrivals 86/132. -/
theorem cell1_arrivals :
    iter 86 1894546 = 1 ∧ iter 132 17050913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1894546 ↔ P 17050913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 1894546 = iter 131 17050913 := by
  decide +kernel
/-- Cell 2 at j = 822: u = 7 + 822*8 = 6583, B = 3791890, arrivals 49/133. -/
theorem cell2_arrivals :
    iter 49 3791890 = 1 ∧ iter 133 34127009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3791890 ↔ P 34127009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3791890 = iter 132 34127009 := by
  decide +kernel
/-- Cell 3 at j = 822: u = 11 + 822*16 = 13163, B = 7581970, arrivals 77/77. -/
theorem cell3_arrivals :
    iter 77 7581970 = 1 ∧ iter 77 68237729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7581970 ↔ P 68237729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 64118. -/
theorem cell3_meet : iter 37 7581970 = iter 37 68237729 := by
  decide +kernel
/-- Cell 4 at j = 822: u = 19 + 822*32 = 26323, B = 15162130, arrivals 154/143. -/
theorem cell4_arrivals :
    iter 154 15162130 = 1 ∧ iter 143 136459169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15162130 ↔ P 136459169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15162130 ≠ iter k 136459169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 822: u = 3 + 822*64 = 52611, B = 30304018, arrivals 90/155. -/
theorem cell5_arrivals :
    iter 90 30304018 = 1 ∧ iter 155 272736161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30304018 ↔ P 272736161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30304018 ≠ iter k 272736161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 822: u = 99 + 822*128 = 105315, B = 60661522, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 60661522 = 1 ∧ iter 145 545953697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60661522 ↔ P 545953697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 98, value 300530. -/
theorem cell6_meet : iter 98 60661522 = iter 98 545953697 := by
  decide +kernel
/-- Cell 7 at j = 822: u = 35 + 822*256 = 210467, B = 121229074, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 121229074 = 1 ∧ iter 108 1091061665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121229074 ↔ P 1091061665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 57, value 173198. -/
theorem cell7_meet : iter 57 121229074 = iter 57 1091061665 := by
  decide +kernel
/-- Cell 8 at j = 822: u = 419 + 822*512 = 421283, B = 242659090, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 242659090 = 1 ∧ iter 112 2183931809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242659090 ↔ P 2183931809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 10944335. -/
theorem cell8_meet : iter 33 242659090 = iter 33 2183931809 := by
  decide +kernel
/-- Cell 9 at j = 822: u = 675 + 822*1024 = 842403, B = 485224210, arrivals 121/148. -/
theorem cell9_arrivals :
    iter 121 485224210 = 1 ∧ iter 148 4367017889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485224210 ↔ P 4367017889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 485224210 ≠ iter k 4367017889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 822: u = 163 + 822*2048 = 1683619, B = 969764626, arrivals 79/206. -/
theorem cell10_arrivals :
    iter 79 969764626 = 1 ∧ iter 206 8727881633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969764626 ↔ P 8727881633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 969764626 ≠ iter k 8727881633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 822: u = 1187 + 822*4096 = 3368099, B = 1940025106, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 1940025106 = 1 ∧ iter 112 17460225953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1940025106 ↔ P 17460225953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 3645767. -/
theorem cell11_meet : iter 36 1940025106 = iter 36 17460225953 := by
  decide +kernel
/-- Cell 12 at j = 822: u = 7331 + 822*8192 = 6741155, B = 3882905362, arrivals 165/81. -/
theorem cell12_arrivals :
    iter 165 3882905362 = 1 ∧ iter 81 34946148257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3882905362 ↔ P 34946148257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 3882905362 = iter 164 34946148257 := by
  decide +kernel
/-- Cell 13 at j = 822: u = 3235 + 822*16384 = 13470883, B = 7759228690, arrivals 209/98. -/
theorem cell13_arrivals :
    iter 209 7759228690 = 1 ∧ iter 98 69833058209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7759228690 ↔ P 69833058209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7759228690 ≠ iter k 69833058209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 822: u = 11427 + 822*32768 = 26946723, B = 15521312530, arrivals 202/99. -/
theorem cell14_arrivals :
    iter 202 15521312530 = 1 ∧ iter 99 139691812769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15521312530 ↔ P 139691812769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15521312530 ≠ iter k 139691812769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 822: u = 27811 + 822*131072 = 107768995, B = 62074941202, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 62074941202 = 1 ∧ iter 128 558674470817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62074941202 ↔ P 558674470817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 103692008. -/
theorem cell16_meet : iter 33 62074941202 = iter 33 558674470817 := by
  decide +kernel
/-- Cell 17 at j = 822: u = 224419 + 822*262144 = 215706787, B = 124247109394, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 124247109394 = 1 ∧ iter 202 1118223984545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124247109394 ↔ P 1118223984545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 124247109394 = iter 201 1118223984545 := by
  decide +kernel
/-- Cell 18 at j = 822: u = 93347 + 822*524288 = 431058083, B = 248289455890, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 248289455890 = 1 ∧ iter 171 2234605103009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248289455890 ↔ P 2234605103009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 87486500. -/
theorem cell18_meet : iter 40 248289455890 = iter 40 2234605103009 := by
  decide +kernel
/-- Cell 28 at j = 822: u = 409824419 + 822*452984832 = 372763356323, B = 214711693242130, arrivals 265/181. -/
theorem cell28_arrivals :
    iter 265 214711693242130 = 1 ∧ iter 181 1932405239179169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214711693242130 ↔ P 1932405239179169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 214711693242130 = iter 264 1932405239179169 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 822: [0, 4, 5, 9, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 947026 ≠ iter k 8523233 ∧
    iter k 15162130 ≠ iter k 136459169 ∧
    iter k 30304018 ≠ iter k 272736161 ∧
    iter k 485224210 ≠ iter k 4367017889 ∧
    iter k 969764626 ≠ iter k 8727881633 ∧
    iter k 7759228690 ≠ iter k 69833058209 ∧
    iter k 15521312530 ≠ iter k 139691812769 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ822
