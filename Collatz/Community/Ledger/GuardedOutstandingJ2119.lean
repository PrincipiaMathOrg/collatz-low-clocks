set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2119.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2119, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2119 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2119.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2119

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










/-- Cell 0 at j = 2119: u = 0 + 2119*2 = 4238, B = 2441170, arrivals 134/115. -/
theorem cell0_arrivals :
    iter 134 2441170 = 1 ∧ iter 115 21970529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2441170 ↔ P 21970529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2441170 ≠ iter k 21970529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2119: u = 1 + 2119*4 = 8477, B = 4882834, arrivals 46/81. -/
theorem cell1_arrivals :
    iter 46 4882834 = 1 ∧ iter 81 43945505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4882834 ↔ P 43945505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4882834 ≠ iter k 43945505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2119: u = 7 + 2119*8 = 16959, B = 9768466, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 9768466 = 1 ∧ iter 79 87916193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9768466 ↔ P 87916193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 293717. -/
theorem cell2_meet : iter 32 9768466 = iter 32 87916193 := by
  decide +kernel
/-- Cell 3 at j = 2119: u = 11 + 2119*16 = 33915, B = 19535122, arrivals 145/213. -/
theorem cell3_arrivals :
    iter 145 19535122 = 1 ∧ iter 213 175816097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19535122 ↔ P 175816097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 212, value 2. -/
theorem cell3_meet : iter 212 19535122 = iter 212 175816097 := by
  decide +kernel
/-- Cell 4 at j = 2119: u = 19 + 2119*32 = 67827, B = 39068434, arrivals 176/103. -/
theorem cell4_arrivals :
    iter 176 39068434 = 1 ∧ iter 103 351615905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39068434 ↔ P 351615905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39068434 ≠ iter k 351615905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2119: u = 3 + 2119*64 = 135619, B = 78116626, arrivals 223/223. -/
theorem cell5_arrivals :
    iter 223 78116626 = 1 ∧ iter 223 703049633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78116626 ↔ P 703049633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 25053806. -/
theorem cell5_meet : iter 27 78116626 = iter 27 703049633 := by
  decide +kernel
/-- Cell 6 at j = 2119: u = 99 + 2119*128 = 271331, B = 156286738, arrivals 151/121. -/
theorem cell6_arrivals :
    iter 151 156286738 = 1 ∧ iter 121 1406580641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156286738 ↔ P 1406580641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 156286738 = iter 150 1406580641 := by
  decide +kernel
/-- Cell 7 at j = 2119: u = 35 + 2119*256 = 542499, B = 312479506, arrivals 168/141. -/
theorem cell7_arrivals :
    iter 168 312479506 = 1 ∧ iter 141 2812315553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312479506 ↔ P 2812315553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 312479506 ≠ iter k 2812315553 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2119: u = 419 + 2119*512 = 1085347, B = 625159954, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 625159954 = 1 ∧ iter 153 5626439585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625159954 ↔ P 5626439585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 7426046. -/
theorem cell8_meet : iter 27 625159954 = iter 27 5626439585 := by
  decide +kernel
/-- Cell 9 at j = 2119: u = 675 + 2119*1024 = 2170531, B = 1250225938, arrivals 151/181. -/
theorem cell9_arrivals :
    iter 151 1250225938 = 1 ∧ iter 181 11252033441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250225938 ↔ P 11252033441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1250225938 = iter 180 11252033441 := by
  decide +kernel
/-- Cell 10 at j = 2119: u = 163 + 2119*2048 = 4339875, B = 2499768082, arrivals 144/228. -/
theorem cell10_arrivals :
    iter 144 2499768082 = 1 ∧ iter 228 22497912737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2499768082 ↔ P 22497912737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 227, value 2. -/
theorem cell10_meet : iter 227 2499768082 = iter 227 22497912737 := by
  decide +kernel
/-- Cell 11 at j = 2119: u = 1187 + 2119*4096 = 8680611, B = 5000032018, arrivals 183/172. -/
theorem cell11_arrivals :
    iter 183 5000032018 = 1 ∧ iter 172 45000288161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5000032018 ↔ P 45000288161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5000032018 ≠ iter k 45000288161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2119: u = 7331 + 2119*8192 = 17366179, B = 10002919186, arrivals 154/157. -/
theorem cell12_arrivals :
    iter 154 10002919186 = 1 ∧ iter 157 90026272673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10002919186 ↔ P 90026272673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10002919186 ≠ iter k 90026272673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2119: u = 3235 + 2119*16384 = 34720931, B = 19999256338, arrivals 166/231. -/
theorem cell13_arrivals :
    iter 166 19999256338 = 1 ∧ iter 231 179993307041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19999256338 ↔ P 179993307041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19999256338 ≠ iter k 179993307041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2119: u = 11427 + 2119*32768 = 69446819, B = 40001367826, arrivals 213/232. -/
theorem cell14_arrivals :
    iter 213 40001367826 = 1 ∧ iter 232 360012310433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40001367826 ↔ P 360012310433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40001367826 ≠ iter k 360012310433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2119: u = 27811 + 2119*131072 = 277769379, B = 159995162386, arrivals 234/158. -/
theorem cell16_arrivals :
    iter 234 159995162386 = 1 ∧ iter 158 1439956461473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159995162386 ↔ P 1439956461473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 159995162386 = iter 233 1439956461473 := by
  decide +kernel
/-- Cell 17 at j = 2119: u = 224419 + 2119*262144 = 555707555, B = 320087551762, arrivals 132/162. -/
theorem cell17_arrivals :
    iter 132 320087551762 = 1 ∧ iter 162 2880787965857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320087551762 ↔ P 2880787965857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 320087551762 = iter 161 2880787965857 := by
  decide +kernel
/-- Cell 18 at j = 2119: u = 93347 + 2119*524288 = 1111059619, B = 639970340626, arrivals 152/236. -/
theorem cell18_arrivals :
    iter 152 639970340626 = 1 ∧ iter 236 5759733065633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639970340626 ↔ P 5759733065633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 235, value 2. -/
theorem cell18_meet : iter 235 639970340626 = iter 235 5759733065633 := by
  decide +kernel
/-- Cell 28 at j = 2119: u = 409824419 + 2119*452984832 = 960284683427, B = 553123977654034, arrivals 298/260. -/
theorem cell28_arrivals :
    iter 298 553123977654034 = 1 ∧ iter 260 4978115798886305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553123977654034 ↔ P 4978115798886305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 553123977654034 = iter 297 4978115798886305 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2119: [0, 1, 4, 7, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2441170 ≠ iter k 21970529 ∧
    iter k 4882834 ≠ iter k 43945505 ∧
    iter k 39068434 ≠ iter k 351615905 ∧
    iter k 312479506 ≠ iter k 2812315553 ∧
    iter k 5000032018 ≠ iter k 45000288161 ∧
    iter k 10002919186 ≠ iter k 90026272673 ∧
    iter k 19999256338 ≠ iter k 179993307041 ∧
    iter k 40001367826 ≠ iter k 360012310433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2119
