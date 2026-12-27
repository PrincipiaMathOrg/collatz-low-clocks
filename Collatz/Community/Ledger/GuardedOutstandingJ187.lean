set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 187.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 187, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 187 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 187.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ187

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










/-- Cell 0 at j = 187: u = 0 + 187*2 = 374, B = 215506, arrivals 94/178. -/
theorem cell0_arrivals :
    iter 94 215506 = 1 ∧ iter 178 1939553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215506 ↔ P 1939553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 215506 = iter 177 1939553 := by
  decide +kernel
/-- Cell 1 at j = 187: u = 1 + 187*4 = 749, B = 431506, arrivals 38/95. -/
theorem cell1_arrivals :
    iter 38 431506 = 1 ∧ iter 95 3883553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431506 ↔ P 3883553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 431506 ≠ iter k 3883553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 187: u = 7 + 187*8 = 1503, B = 865810, arrivals 66/123. -/
theorem cell2_arrivals :
    iter 66 865810 = 1 ∧ iter 123 7792289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865810 ↔ P 7792289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 865810 ≠ iter k 7792289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 187: u = 11 + 187*16 = 3003, B = 1729810, arrivals 67/143. -/
theorem cell3_arrivals :
    iter 67 1729810 = 1 ∧ iter 143 15568289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1729810 ↔ P 15568289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 1729810 = iter 142 15568289 := by
  decide +kernel
/-- Cell 4 at j = 187: u = 19 + 187*32 = 6003, B = 3457810, arrivals 125/163. -/
theorem cell4_arrivals :
    iter 125 3457810 = 1 ∧ iter 163 31120289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3457810 ↔ P 31120289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 3457810 = iter 162 31120289 := by
  decide +kernel
/-- Cell 5 at j = 187: u = 3 + 187*64 = 11971, B = 6895378, arrivals 137/229. -/
theorem cell5_arrivals :
    iter 137 6895378 = 1 ∧ iter 229 62058401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6895378 ↔ P 62058401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 228, value 2. -/
theorem cell5_meet : iter 228 6895378 = iter 228 62058401 := by
  decide +kernel
/-- Cell 6 at j = 187: u = 99 + 187*128 = 24035, B = 13844242, arrivals 138/108. -/
theorem cell6_arrivals :
    iter 138 13844242 = 1 ∧ iter 108 124598177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13844242 ↔ P 124598177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 137, value 2. -/
theorem cell6_meet : iter 137 13844242 = iter 137 124598177 := by
  decide +kernel
/-- Cell 7 at j = 187: u = 35 + 187*256 = 47907, B = 27594514, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 27594514 = 1 ∧ iter 74 248350625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27594514 ↔ P 248350625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 2950067. -/
theorem cell7_meet : iter 27 27594514 = iter 27 248350625 := by
  decide +kernel
/-- Cell 8 at j = 187: u = 419 + 187*512 = 96163, B = 55389970, arrivals 121/110. -/
theorem cell8_arrivals :
    iter 121 55389970 = 1 ∧ iter 110 498509729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55389970 ↔ P 498509729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 55389970 ≠ iter k 498509729 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 187: u = 675 + 187*1024 = 192163, B = 110685970, arrivals 141/149. -/
theorem cell9_arrivals :
    iter 141 110685970 = 1 ∧ iter 149 996173729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110685970 ↔ P 996173729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 110685970 = iter 148 996173729 := by
  decide +kernel
/-- Cell 10 at j = 187: u = 163 + 187*2048 = 383139, B = 220688146, arrivals 77/196. -/
theorem cell10_arrivals :
    iter 77 220688146 = 1 ∧ iter 196 1986193313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220688146 ↔ P 1986193313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 220688146 ≠ iter k 1986193313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 187: u = 1187 + 187*4096 = 767139, B = 441872146, arrivals 105/189. -/
theorem cell11_arrivals :
    iter 105 441872146 = 1 ∧ iter 189 3976849313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441872146 ↔ P 3976849313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 441872146 = iter 188 3976849313 := by
  decide +kernel
/-- Cell 12 at j = 187: u = 7331 + 187*8192 = 1539235, B = 886599442, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 886599442 = 1 ∧ iter 117 7979394977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886599442 ↔ P 7979394977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 1014464. -/
theorem cell12_meet : iter 70 886599442 = iter 70 7979394977 := by
  decide +kernel
/-- Cell 13 at j = 187: u = 3235 + 187*16384 = 3067043, B = 1766616850, arrivals 218/115. -/
theorem cell13_arrivals :
    iter 218 1766616850 = 1 ∧ iter 115 15899551649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1766616850 ↔ P 15899551649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1766616850 ≠ iter k 15899551649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 187: u = 11427 + 187*32768 = 6139043, B = 3536088850, arrivals 116/192. -/
theorem cell14_arrivals :
    iter 116 3536088850 = 1 ∧ iter 192 31824799649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3536088850 ↔ P 31824799649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 3536088850 = iter 191 31824799649 := by
  decide +kernel
/-- Cell 16 at j = 187: u = 27811 + 187*131072 = 24538275, B = 14134046482, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 14134046482 = 1 ∧ iter 118 127206418337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14134046482 ↔ P 127206418337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 27982190. -/
theorem cell16_meet : iter 28 14134046482 = iter 28 127206418337 := by
  decide +kernel
/-- Cell 17 at j = 187: u = 224419 + 187*262144 = 49245347, B = 28365319954, arrivals 249/122. -/
theorem cell17_arrivals :
    iter 249 28365319954 = 1 ∧ iter 122 255287879585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28365319954 ↔ P 255287879585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 28365319954 ≠ iter k 255287879585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 187: u = 93347 + 187*524288 = 98135203, B = 56525877010, arrivals 74/196. -/
theorem cell18_arrivals :
    iter 74 56525877010 = 1 ∧ iter 196 508732893089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56525877010 ↔ P 508732893089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 56525877010 = iter 195 508732893089 := by
  decide +kernel
/-- Cell 28 at j = 187: u = 409824419 + 187*452984832 = 85117988003, B = 49027961089810, arrivals 223/255. -/
theorem cell28_arrivals :
    iter 223 49027961089810 = 1 ∧ iter 255 441251649808289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49027961089810 ↔ P 441251649808289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 49027961089810 = iter 254 441251649808289 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 187: [1, 2, 8, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 431506 ≠ iter k 3883553 ∧
    iter k 865810 ≠ iter k 7792289 ∧
    iter k 55389970 ≠ iter k 498509729 ∧
    iter k 220688146 ≠ iter k 1986193313 ∧
    iter k 1766616850 ≠ iter k 15899551649 ∧
    iter k 28365319954 ≠ iter k 255287879585 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ187
