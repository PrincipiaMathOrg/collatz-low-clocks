set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4071.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4071, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4071 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4071.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4071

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










/-- Cell 0 at j = 4071: u = 0 + 4071*2 = 8142, B = 4689874, arrivals 54/54. -/
theorem cell0_arrivals :
    iter 54 4689874 = 1 ∧ iter 54 42208865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4689874 ↔ P 42208865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 704276. -/
theorem cell0_meet : iter 17 4689874 = iter 17 42208865 := by
  decide +kernel
/-- Cell 1 at j = 4071: u = 1 + 4071*4 = 16285, B = 9380242, arrivals 136/90. -/
theorem cell1_arrivals :
    iter 136 9380242 = 1 ∧ iter 90 84422177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9380242 ↔ P 84422177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9380242 = iter 135 84422177 := by
  decide +kernel
/-- Cell 2 at j = 4071: u = 7 + 4071*8 = 32575, B = 18763282, arrivals 148/137. -/
theorem cell2_arrivals :
    iter 148 18763282 = 1 ∧ iter 137 168869537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18763282 ↔ P 168869537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18763282 ≠ iter k 168869537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4071: u = 11 + 4071*16 = 65147, B = 37524754, arrivals 130/122. -/
theorem cell3_arrivals :
    iter 130 37524754 = 1 ∧ iter 122 337722785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37524754 ↔ P 337722785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 37524754 = iter 129 337722785 := by
  decide +kernel
/-- Cell 4 at j = 4071: u = 19 + 4071*32 = 130291, B = 75047698, arrivals 131/139. -/
theorem cell4_arrivals :
    iter 131 75047698 = 1 ∧ iter 139 675429281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75047698 ↔ P 675429281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 75047698 = iter 138 675429281 := by
  decide +kernel
/-- Cell 5 at j = 4071: u = 3 + 4071*64 = 260547, B = 150075154, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 150075154 = 1 ∧ iter 94 1350676385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150075154 ↔ P 1350676385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 10152965. -/
theorem cell5_meet : iter 34 150075154 = iter 34 1350676385 := by
  decide +kernel
/-- Cell 6 at j = 4071: u = 99 + 4071*128 = 521187, B = 300203794, arrivals 152/141. -/
theorem cell6_arrivals :
    iter 152 300203794 = 1 ∧ iter 141 2701834145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300203794 ↔ P 2701834145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 300203794 ≠ iter k 2701834145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4071: u = 35 + 4071*256 = 1042211, B = 600313618, arrivals 207/80. -/
theorem cell7_arrivals :
    iter 207 600313618 = 1 ∧ iter 80 5402822561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600313618 ↔ P 5402822561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 600313618 ≠ iter k 5402822561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4071: u = 419 + 4071*512 = 2084771, B = 1200828178, arrivals 81/143. -/
theorem cell8_arrivals :
    iter 81 1200828178 = 1 ∧ iter 143 10807453601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200828178 ↔ P 10807453601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 1200828178 = iter 142 10807453601 := by
  decide +kernel
/-- Cell 9 at j = 4071: u = 675 + 4071*1024 = 4169379, B = 2401562386, arrivals 82/82. -/
theorem cell9_arrivals :
    iter 82 2401562386 = 1 ∧ iter 82 21614061473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2401562386 ↔ P 21614061473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 3565910. -/
theorem cell9_meet : iter 30 2401562386 = iter 30 21614061473 := by
  decide +kernel
/-- Cell 10 at j = 4071: u = 163 + 4071*2048 = 8337571, B = 4802440978, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 4802440978 = 1 ∧ iter 145 43221968801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4802440978 ↔ P 43221968801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 173. -/
theorem cell10_meet : iter 123 4802440978 = iter 123 43221968801 := by
  decide +kernel
/-- Cell 11 at j = 4071: u = 1187 + 4071*4096 = 16676003, B = 9605377810, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 9605377810 = 1 ∧ iter 146 86448400289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9605377810 ↔ P 86448400289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 692. -/
theorem cell11_meet : iter 122 9605377810 = iter 122 86448400289 := by
  decide +kernel
/-- Cell 12 at j = 4071: u = 7331 + 4071*8192 = 33356963, B = 19213610770, arrivals 139/196. -/
theorem cell12_arrivals :
    iter 139 19213610770 = 1 ∧ iter 196 172922496929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19213610770 ↔ P 172922496929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19213610770 ≠ iter k 172922496929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4071: u = 3235 + 4071*16384 = 66702499, B = 38420639506, arrivals 86/116. -/
theorem cell13_arrivals :
    iter 86 38420639506 = 1 ∧ iter 116 345785755553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38420639506 ↔ P 345785755553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 115, value 2. -/
theorem cell13_meet : iter 115 38420639506 = iter 115 345785755553 := by
  decide +kernel
/-- Cell 14 at j = 4071: u = 11427 + 4071*32768 = 133409955, B = 76844134162, arrivals 133/298. -/
theorem cell14_arrivals :
    iter 133 76844134162 = 1 ∧ iter 298 691597207457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76844134162 ↔ P 691597207457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76844134162 ≠ iter k 691597207457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4071: u = 27811 + 4071*131072 = 533621923, B = 307366227730, arrivals 89/151. -/
theorem cell16_arrivals :
    iter 89 307366227730 = 1 ∧ iter 151 2766296049569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307366227730 ↔ P 2766296049569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 307366227730 = iter 150 2766296049569 := by
  decide +kernel
/-- Cell 17 at j = 4071: u = 224419 + 4071*262144 = 1067412643, B = 614829682450, arrivals 152/293. -/
theorem cell17_arrivals :
    iter 152 614829682450 = 1 ∧ iter 293 5533467142049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614829682450 ↔ P 5533467142049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 614829682450 ≠ iter k 5533467142049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4071: u = 93347 + 4071*524288 = 2134469795, B = 1229454602002, arrivals 91/175. -/
theorem cell18_arrivals :
    iter 91 1229454602002 = 1 ∧ iter 175 11065091418017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229454602002 ↔ P 11065091418017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1229454602002 = iter 174 11065091418017 := by
  decide +kernel
/-- Cell 28 at j = 4071: u = 409824419 + 4071*452984832 = 1844511075491, B = 1062438379482898, arrivals 223/223. -/
theorem cell28_arrivals :
    iter 223 1062438379482898 = 1 ∧ iter 223 9561945415346081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062438379482898 ↔ P 9561945415346081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 52644019898. -/
theorem cell28_meet : iter 46 1062438379482898 = iter 46 9561945415346081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4071: [2, 6, 7, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18763282 ≠ iter k 168869537 ∧
    iter k 300203794 ≠ iter k 2701834145 ∧
    iter k 600313618 ≠ iter k 5402822561 ∧
    iter k 19213610770 ≠ iter k 172922496929 ∧
    iter k 76844134162 ≠ iter k 691597207457 ∧
    iter k 614829682450 ≠ iter k 5533467142049 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4071
