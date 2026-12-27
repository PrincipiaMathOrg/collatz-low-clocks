set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3052.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3052, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3052 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3052.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3052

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










/-- Cell 0 at j = 3052: u = 0 + 3052*2 = 6104, B = 3515986, arrivals 52/101. -/
theorem cell0_arrivals :
    iter 52 3515986 = 1 ∧ iter 101 31643873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3515986 ↔ P 31643873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3515986 ≠ iter k 31643873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3052: u = 1 + 3052*4 = 12209, B = 7032466, arrivals 53/145. -/
theorem cell1_arrivals :
    iter 53 7032466 = 1 ∧ iter 145 63292193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7032466 ↔ P 63292193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7032466 = iter 144 63292193 := by
  decide +kernel
/-- Cell 2 at j = 3052: u = 7 + 3052*8 = 24423, B = 14067730, arrivals 146/146. -/
theorem cell2_arrivals :
    iter 146 14067730 = 1 ∧ iter 146 126609569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14067730 ↔ P 126609569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 42347. -/
theorem cell2_meet : iter 48 14067730 = iter 48 126609569 := by
  decide +kernel
/-- Cell 3 at j = 3052: u = 11 + 3052*16 = 48843, B = 28133650, arrivals 90/204. -/
theorem cell3_arrivals :
    iter 90 28133650 = 1 ∧ iter 204 253202849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28133650 ↔ P 253202849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 28133650 = iter 203 253202849 := by
  decide +kernel
/-- Cell 4 at j = 3052: u = 19 + 3052*32 = 97683, B = 56265490, arrivals 105/240. -/
theorem cell4_arrivals :
    iter 105 56265490 = 1 ∧ iter 240 506389409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56265490 ↔ P 506389409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56265490 ≠ iter k 506389409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3052: u = 3 + 3052*64 = 195331, B = 112510738, arrivals 106/138. -/
theorem cell5_arrivals :
    iter 106 112510738 = 1 ∧ iter 138 1012596641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112510738 ↔ P 1012596641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 112510738 = iter 137 1012596641 := by
  decide +kernel
/-- Cell 6 at j = 3052: u = 99 + 3052*128 = 390755, B = 225074962, arrivals 107/93. -/
theorem cell6_arrivals :
    iter 107 225074962 = 1 ∧ iter 93 2025674657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225074962 ↔ P 2025674657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 225074962 = iter 106 2025674657 := by
  decide +kernel
/-- Cell 7 at j = 3052: u = 35 + 3052*256 = 781347, B = 450055954, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 450055954 = 1 ∧ iter 108 4050503585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450055954 ↔ P 4050503585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45056414. -/
theorem cell7_meet : iter 16 450055954 = iter 16 4050503585 := by
  decide +kernel
/-- Cell 8 at j = 3052: u = 419 + 3052*512 = 1563043, B = 900312850, arrivals 79/141. -/
theorem cell8_arrivals :
    iter 79 900312850 = 1 ∧ iter 141 8102815649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900312850 ↔ P 8102815649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 900312850 = iter 140 8102815649 := by
  decide +kernel
/-- Cell 9 at j = 3052: u = 675 + 3052*1024 = 3125923, B = 1800531730, arrivals 110/153. -/
theorem cell9_arrivals :
    iter 110 1800531730 = 1 ∧ iter 153 16204785569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1800531730 ↔ P 16204785569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1800531730 ≠ iter k 16204785569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3052: u = 163 + 3052*2048 = 6250659, B = 3600379666, arrivals 111/200. -/
theorem cell10_arrivals :
    iter 111 3600379666 = 1 ∧ iter 200 32403416993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3600379666 ↔ P 32403416993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3600379666 ≠ iter k 32403416993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3052: u = 1187 + 3052*4096 = 12502179, B = 7201255186, arrivals 112/147. -/
theorem cell11_arrivals :
    iter 112 7201255186 = 1 ∧ iter 147 64811296673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7201255186 ↔ P 64811296673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7201255186 ≠ iter k 64811296673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3052: u = 7331 + 3052*8192 = 25009315, B = 14405365522, arrivals 113/210. -/
theorem cell12_arrivals :
    iter 113 14405365522 = 1 ∧ iter 210 129648289697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14405365522 ↔ P 129648289697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14405365522 ≠ iter k 129648289697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3052: u = 3235 + 3052*16384 = 50007203, B = 28804149010, arrivals 287/203. -/
theorem cell13_arrivals :
    iter 287 28804149010 = 1 ∧ iter 203 259237341089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28804149010 ↔ P 259237341089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 286, value 2. -/
theorem cell13_meet : iter 286 28804149010 = iter 286 259237341089 := by
  decide +kernel
/-- Cell 14 at j = 3052: u = 11427 + 3052*32768 = 100019363, B = 57611153170, arrivals 115/215. -/
theorem cell14_arrivals :
    iter 115 57611153170 = 1 ∧ iter 215 518500378529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57611153170 ↔ P 518500378529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 57611153170 = iter 214 518500378529 := by
  decide +kernel
/-- Cell 16 at j = 3052: u = 27811 + 3052*131072 = 400059555, B = 230434303762, arrivals 117/347. -/
theorem cell16_arrivals :
    iter 117 230434303762 = 1 ∧ iter 347 2073908733857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230434303762 ↔ P 2073908733857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 346, value 2. -/
theorem cell16_meet : iter 346 230434303762 = iter 346 2073908733857 := by
  decide +kernel
/-- Cell 17 at j = 3052: u = 224419 + 3052*262144 = 800287907, B = 460965834514, arrivals 88/226. -/
theorem cell17_arrivals :
    iter 88 460965834514 = 1 ∧ iter 226 4148692510625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460965834514 ↔ P 4148692510625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 460965834514 = iter 225 4148692510625 := by
  decide +kernel
/-- Cell 18 at j = 3052: u = 93347 + 3052*524288 = 1600220323, B = 921726906130, arrivals 119/151. -/
theorem cell18_arrivals :
    iter 119 921726906130 = 1 ∧ iter 151 8295542155169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921726906130 ↔ P 8295542155169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 921726906130 = iter 150 8295542155169 := by
  decide +kernel
/-- Cell 28 at j = 3052: u = 409824419 + 3052*452984832 = 1382919531683, B = 796561650249490, arrivals 221/224. -/
theorem cell28_arrivals :
    iter 221 796561650249490 = 1 ∧ iter 224 7169054852245409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796561650249490 ↔ P 7169054852245409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 796561650249490 ≠ iter k 7169054852245409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3052: [0, 4, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3515986 ≠ iter k 31643873 ∧
    iter k 56265490 ≠ iter k 506389409 ∧
    iter k 1800531730 ≠ iter k 16204785569 ∧
    iter k 3600379666 ≠ iter k 32403416993 ∧
    iter k 7201255186 ≠ iter k 64811296673 ∧
    iter k 14405365522 ≠ iter k 129648289697 ∧
    iter k 796561650249490 ≠ iter k 7169054852245409 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3052
