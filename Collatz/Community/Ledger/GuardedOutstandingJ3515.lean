set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3515.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3515, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3515 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3515.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3515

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










/-- Cell 0 at j = 3515: u = 0 + 3515*2 = 7030, B = 4049362, arrivals 60/92. -/
theorem cell0_arrivals :
    iter 60 4049362 = 1 ∧ iter 92 36444257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4049362 ↔ P 36444257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 4049362 = iter 91 36444257 := by
  decide +kernel
/-- Cell 1 at j = 3515: u = 1 + 3515*4 = 14061, B = 8099218, arrivals 85/150. -/
theorem cell1_arrivals :
    iter 85 8099218 = 1 ∧ iter 150 72892961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8099218 ↔ P 72892961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8099218 ≠ iter k 72892961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3515: u = 7 + 3515*8 = 28127, B = 16201234, arrivals 124/151. -/
theorem cell2_arrivals :
    iter 124 16201234 = 1 ∧ iter 151 145811105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16201234 ↔ P 145811105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16201234 ≠ iter k 145811105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3515: u = 11 + 3515*16 = 56251, B = 32400658, arrivals 171/236. -/
theorem cell3_arrivals :
    iter 171 32400658 = 1 ∧ iter 236 291605921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32400658 ↔ P 291605921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32400658 ≠ iter k 291605921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3515: u = 19 + 3515*32 = 112499, B = 64799506, arrivals 172/145. -/
theorem cell4_arrivals :
    iter 172 64799506 = 1 ∧ iter 145 583195553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64799506 ↔ P 583195553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64799506 ≠ iter k 583195553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3515: u = 3 + 3515*64 = 224963, B = 129578770, arrivals 97/108. -/
theorem cell5_arrivals :
    iter 97 129578770 = 1 ∧ iter 108 1166208929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129578770 ↔ P 1166208929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129578770 ≠ iter k 1166208929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3515: u = 99 + 3515*128 = 450019, B = 259211026, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 259211026 = 1 ∧ iter 150 2332899233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259211026 ↔ P 2332899233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 124702436. -/
theorem cell6_meet : iter 28 259211026 = iter 28 2332899233 := by
  decide +kernel
/-- Cell 7 at j = 3515: u = 35 + 3515*256 = 899875, B = 518328082, arrivals 140/151. -/
theorem cell7_arrivals :
    iter 140 518328082 = 1 ∧ iter 151 4664952737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518328082 ↔ P 4664952737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 518328082 ≠ iter k 4664952737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3515: u = 419 + 3515*512 = 1800099, B = 1036857106, arrivals 152/241. -/
theorem cell8_arrivals :
    iter 152 1036857106 = 1 ∧ iter 241 9331713953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036857106 ↔ P 9331713953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1036857106 ≠ iter k 9331713953 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3515: u = 675 + 3515*1024 = 3600035, B = 2073620242, arrivals 169/153. -/
theorem cell9_arrivals :
    iter 169 2073620242 = 1 ∧ iter 153 18662582177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2073620242 ↔ P 18662582177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2073620242 = iter 168 18662582177 := by
  decide +kernel
/-- Cell 10 at j = 3515: u = 163 + 3515*2048 = 7198883, B = 4146556690, arrivals 159/113. -/
theorem cell10_arrivals :
    iter 159 4146556690 = 1 ∧ iter 113 37319010209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4146556690 ↔ P 37319010209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4146556690 = iter 158 37319010209 := by
  decide +kernel
/-- Cell 11 at j = 3515: u = 1187 + 3515*4096 = 14398627, B = 8293609234, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8293609234 = 1 ∧ iter 141 74642483105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8293609234 ↔ P 74642483105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 674060555. -/
theorem cell11_meet : iter 48 8293609234 = iter 48 74642483105 := by
  decide +kernel
/-- Cell 12 at j = 3515: u = 7331 + 3515*8192 = 28802211, B = 16590073618, arrivals 245/145. -/
theorem cell12_arrivals :
    iter 245 16590073618 = 1 ∧ iter 145 149310662561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16590073618 ↔ P 149310662561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16590073618 = iter 244 149310662561 := by
  decide +kernel
/-- Cell 13 at j = 3515: u = 3235 + 3515*16384 = 57592995, B = 33173565202, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 33173565202 = 1 ∧ iter 162 298562086817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33173565202 ↔ P 298562086817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 88762844. -/
theorem cell13_meet : iter 45 33173565202 = iter 45 298562086817 := by
  decide +kernel
/-- Cell 14 at j = 3515: u = 11427 + 3515*32768 = 115190947, B = 66349985554, arrivals 247/147. -/
theorem cell14_arrivals :
    iter 247 66349985554 = 1 ∧ iter 147 597149869985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66349985554 ↔ P 597149869985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 66349985554 = iter 246 597149869985 := by
  decide +kernel
/-- Cell 16 at j = 3515: u = 27811 + 3515*131072 = 460745891, B = 265389633298, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 265389633298 = 1 ∧ iter 176 2388506699681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265389633298 ↔ P 2388506699681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 525410966. -/
theorem cell16_meet : iter 28 265389633298 = iter 28 2388506699681 := by
  decide +kernel
/-- Cell 17 at j = 3515: u = 224419 + 3515*262144 = 921660579, B = 530876493586, arrivals 185/147. -/
theorem cell17_arrivals :
    iter 185 530876493586 = 1 ∧ iter 147 4777888442273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530876493586 ↔ P 4777888442273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 530876493586 = iter 184 4777888442273 := by
  decide +kernel
/-- Cell 18 at j = 3515: u = 93347 + 3515*524288 = 1842965667, B = 1061548224274, arrivals 151/251. -/
theorem cell18_arrivals :
    iter 151 1061548224274 = 1 ∧ iter 251 9553934018465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061548224274 ↔ P 9553934018465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1061548224274 = iter 250 9553934018465 := by
  decide +kernel
/-- Cell 28 at j = 3515: u = 409824419 + 3515*452984832 = 1592651508899, B = 917367269125906, arrivals 332/167. -/
theorem cell28_arrivals :
    iter 332 917367269125906 = 1 ∧ iter 167 8256305422133153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917367269125906 ↔ P 8256305422133153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 917367269125906 ≠ iter k 8256305422133153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3515: [1, 2, 3, 4, 5, 7, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8099218 ≠ iter k 72892961 ∧
    iter k 16201234 ≠ iter k 145811105 ∧
    iter k 32400658 ≠ iter k 291605921 ∧
    iter k 64799506 ≠ iter k 583195553 ∧
    iter k 129578770 ≠ iter k 1166208929 ∧
    iter k 518328082 ≠ iter k 4664952737 ∧
    iter k 1036857106 ≠ iter k 9331713953 ∧
    iter k 917367269125906 ≠ iter k 8256305422133153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3515
