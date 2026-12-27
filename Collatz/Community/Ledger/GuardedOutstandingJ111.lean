set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 111.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 111, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 111 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 111.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ111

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










/-- Cell 0 at j = 111: u = 0 + 111*2 = 222, B = 127954, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 127954 = 1 ∧ iter 144 1151585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127954 ↔ P 1151585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 47. -/
theorem cell0_meet : iter 78 127954 = iter 78 1151585 := by
  decide +kernel
/-- Cell 1 at j = 111: u = 1 + 111*4 = 445, B = 256402, arrivals 69/126. -/
theorem cell1_arrivals :
    iter 69 256402 = 1 ∧ iter 126 2307617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256402 ↔ P 2307617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 256402 ≠ iter k 2307617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 111: u = 7 + 111*8 = 895, B = 515602, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 515602 = 1 ∧ iter 100 4640417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515602 ↔ P 4640417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 13781. -/
theorem cell2_meet : iter 29 515602 = iter 29 4640417 := by
  decide +kernel
/-- Cell 3 at j = 111: u = 11 + 111*16 = 1787, B = 1029394, arrivals 39/128. -/
theorem cell3_arrivals :
    iter 39 1029394 = 1 ∧ iter 128 9264545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029394 ↔ P 9264545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1029394 ≠ iter k 9264545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 111: u = 19 + 111*32 = 3571, B = 2056978, arrivals 129/167. -/
theorem cell4_arrivals :
    iter 129 2056978 = 1 ∧ iter 167 18512801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2056978 ↔ P 18512801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 2056978 = iter 166 18512801 := by
  decide +kernel
/-- Cell 5 at j = 111: u = 3 + 111*64 = 7107, B = 4093714, arrivals 195/111. -/
theorem cell5_arrivals :
    iter 195 4093714 = 1 ∧ iter 111 36843425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4093714 ↔ P 36843425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 4093714 = iter 194 36843425 := by
  decide +kernel
/-- Cell 6 at j = 111: u = 99 + 111*128 = 14307, B = 8240914, arrivals 96/104. -/
theorem cell6_arrivals :
    iter 96 8240914 = 1 ∧ iter 104 74168225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8240914 ↔ P 74168225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 2. -/
theorem cell6_meet : iter 103 8240914 = iter 103 74168225 := by
  decide +kernel
/-- Cell 7 at j = 111: u = 35 + 111*256 = 28451, B = 16387858, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 16387858 = 1 ∧ iter 151 147490721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16387858 ↔ P 147490721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 3691433. -/
theorem cell7_meet : iter 18 16387858 = iter 18 147490721 := by
  decide +kernel
/-- Cell 8 at j = 111: u = 419 + 111*512 = 57251, B = 32976658, arrivals 152/141. -/
theorem cell8_arrivals :
    iter 152 32976658 = 1 ∧ iter 141 296789921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32976658 ↔ P 296789921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 32976658 ≠ iter k 296789921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 111: u = 675 + 111*1024 = 114339, B = 65859346, arrivals 142/172. -/
theorem cell9_arrivals :
    iter 142 65859346 = 1 ∧ iter 172 592734113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65859346 ↔ P 592734113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 65859346 = iter 171 592734113 := by
  decide +kernel
/-- Cell 10 at j = 111: u = 163 + 111*2048 = 227491, B = 131034898, arrivals 78/116. -/
theorem cell10_arrivals :
    iter 78 131034898 = 1 ∧ iter 116 1179314081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131034898 ↔ P 1179314081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 131034898 = iter 115 1179314081 := by
  decide +kernel
/-- Cell 11 at j = 111: u = 1187 + 111*4096 = 455843, B = 262565650, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 262565650 = 1 ∧ iter 128 2363090849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262565650 ↔ P 2363090849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 83360. -/
theorem cell11_meet : iter 56 262565650 = iter 56 2363090849 := by
  decide +kernel
/-- Cell 12 at j = 111: u = 7331 + 111*8192 = 916643, B = 527986450, arrivals 129/129. -/
theorem cell12_arrivals :
    iter 129 527986450 = 1 ∧ iter 129 4751878049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527986450 ↔ P 4751878049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 1658. -/
theorem cell12_meet : iter 69 527986450 = iter 69 4751878049 := by
  decide +kernel
/-- Cell 13 at j = 111: u = 3235 + 111*16384 = 1821859, B = 1049390866, arrivals 84/84. -/
theorem cell13_arrivals :
    iter 84 1049390866 = 1 ∧ iter 84 9444517793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049390866 ↔ P 9444517793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 1168625. -/
theorem cell13_meet : iter 32 1049390866 = iter 32 9444517793 := by
  decide +kernel
/-- Cell 14 at j = 111: u = 11427 + 111*32768 = 3648675, B = 2101636882, arrivals 93/223. -/
theorem cell14_arrivals :
    iter 93 2101636882 = 1 ∧ iter 223 18914731937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2101636882 ↔ P 18914731937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 2101636882 = iter 222 18914731937 := by
  decide +kernel
/-- Cell 16 at j = 111: u = 27811 + 111*131072 = 14576803, B = 8396238610, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 8396238610 = 1 ∧ iter 179 75566147489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8396238610 ↔ P 75566147489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 6656564. -/
theorem cell16_meet : iter 42 8396238610 = iter 42 75566147489 := by
  decide +kernel
/-- Cell 17 at j = 111: u = 224419 + 111*262144 = 29322403, B = 16889704210, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 16889704210 = 1 ∧ iter 180 152007337889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16889704210 ↔ P 152007337889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 182. -/
theorem cell17_meet : iter 120 16889704210 = iter 120 152007337889 := by
  decide +kernel
/-- Cell 18 at j = 111: u = 93347 + 111*524288 = 58289315, B = 33574645522, arrivals 181/200. -/
theorem cell18_arrivals :
    iter 181 33574645522 = 1 ∧ iter 200 302171809697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33574645522 ↔ P 302171809697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 33574645522 ≠ iter k 302171809697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 111: u = 409824419 + 111*452984832 = 50691140771, B = 29198097084178, arrivals 213/232. -/
theorem cell28_arrivals :
    iter 213 29198097084178 = 1 ∧ iter 232 262782873757601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29198097084178 ↔ P 262782873757601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 29198097084178 ≠ iter k 262782873757601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 111: [1, 3, 8, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 256402 ≠ iter k 2307617 ∧
    iter k 1029394 ≠ iter k 9264545 ∧
    iter k 32976658 ≠ iter k 296789921 ∧
    iter k 33574645522 ≠ iter k 302171809697 ∧
    iter k 29198097084178 ≠ iter k 262782873757601 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ111
