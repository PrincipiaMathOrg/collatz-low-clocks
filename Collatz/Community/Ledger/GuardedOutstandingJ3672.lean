set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3672.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3672, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3672 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3672.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3672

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










/-- Cell 0 at j = 3672: u = 0 + 3672*2 = 7344, B = 4230226, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4230226 = 1 ∧ iter 138 38072033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4230226 ↔ P 38072033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 31799. -/
theorem cell0_meet : iter 34 4230226 = iter 34 38072033 := by
  decide +kernel
/-- Cell 1 at j = 3672: u = 1 + 3672*4 = 14689, B = 8460946, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 8460946 = 1 ∧ iter 74 76148513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8460946 ↔ P 76148513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 119117. -/
theorem cell1_meet : iter 22 8460946 = iter 22 76148513 := by
  decide +kernel
/-- Cell 2 at j = 3672: u = 7 + 3672*8 = 29383, B = 16924690, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 16924690 = 1 ∧ iter 121 152322209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16924690 ↔ P 152322209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 2153. -/
theorem cell2_meet : iter 70 16924690 = iter 70 152322209 := by
  decide +kernel
/-- Cell 3 at j = 3672: u = 11 + 3672*16 = 58763, B = 33847570, arrivals 198/198. -/
theorem cell3_arrivals :
    iter 198 33847570 = 1 ∧ iter 198 304628129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33847570 ↔ P 304628129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 2203247. -/
theorem cell3_meet : iter 61 33847570 = iter 61 304628129 := by
  decide +kernel
/-- Cell 4 at j = 3672: u = 19 + 3672*32 = 117523, B = 67693330, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 67693330 = 1 ∧ iter 77 609239969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67693330 ↔ P 609239969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 1809236. -/
theorem cell4_meet : iter 29 67693330 = iter 29 609239969 := by
  decide +kernel
/-- Cell 5 at j = 3672: u = 3 + 3672*64 = 235011, B = 135366418, arrivals 143/116. -/
theorem cell5_arrivals :
    iter 143 135366418 = 1 ∧ iter 116 1218297761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135366418 ↔ P 1218297761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135366418 ≠ iter k 1218297761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3672: u = 99 + 3672*128 = 470115, B = 270786322, arrivals 125/163. -/
theorem cell6_arrivals :
    iter 125 270786322 = 1 ∧ iter 163 2437076897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270786322 ↔ P 2437076897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 270786322 = iter 162 2437076897 := by
  decide +kernel
/-- Cell 7 at j = 3672: u = 35 + 3672*256 = 940067, B = 541478674, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 541478674 = 1 ∧ iter 126 4873308065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541478674 ↔ P 4873308065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54209009. -/
theorem cell7_meet : iter 16 541478674 = iter 16 4873308065 := by
  decide +kernel
/-- Cell 8 at j = 3672: u = 419 + 3672*512 = 1880483, B = 1083158290, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1083158290 = 1 ∧ iter 127 9748424609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083158290 ↔ P 9748424609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 81328601. -/
theorem cell8_meet : iter 18 1083158290 = iter 18 9748424609 := by
  decide +kernel
/-- Cell 9 at j = 3672: u = 675 + 3672*1024 = 3760803, B = 2166222610, arrivals 128/120. -/
theorem cell9_arrivals :
    iter 128 2166222610 = 1 ∧ iter 120 19496003489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2166222610 ↔ P 19496003489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2166222610 = iter 127 19496003489 := by
  decide +kernel
/-- Cell 10 at j = 3672: u = 163 + 3672*2048 = 7520419, B = 4331761426, arrivals 83/194. -/
theorem cell10_arrivals :
    iter 83 4331761426 = 1 ∧ iter 194 38985852833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4331761426 ↔ P 38985852833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4331761426 ≠ iter k 38985852833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3672: u = 1187 + 3672*4096 = 15041699, B = 8664018706, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8664018706 = 1 ∧ iter 130 77976168353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8664018706 ↔ P 77976168353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 173. -/
theorem cell11_meet : iter 108 8664018706 = iter 108 77976168353 := by
  decide +kernel
/-- Cell 12 at j = 3672: u = 7331 + 3672*8192 = 30088355, B = 17330892562, arrivals 131/169. -/
theorem cell12_arrivals :
    iter 131 17330892562 = 1 ∧ iter 169 155978033057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17330892562 ↔ P 155978033057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 17330892562 = iter 168 155978033057 := by
  decide +kernel
/-- Cell 13 at j = 3672: u = 3235 + 3672*16384 = 60165283, B = 34655203090, arrivals 124/170. -/
theorem cell13_arrivals :
    iter 124 34655203090 = 1 ∧ iter 170 311896827809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34655203090 ↔ P 311896827809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 34655203090 = iter 169 311896827809 := by
  decide +kernel
/-- Cell 14 at j = 3672: u = 11427 + 3672*32768 = 120335523, B = 69313261330, arrivals 125/209. -/
theorem cell14_arrivals :
    iter 125 69313261330 = 1 ∧ iter 209 623819351969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69313261330 ↔ P 623819351969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 69313261330 = iter 208 623819351969 := by
  decide +kernel
/-- Cell 16 at j = 3672: u = 27811 + 3672*131072 = 481324195, B = 277242736402, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 277242736402 = 1 ∧ iter 135 2495184627617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277242736402 ↔ P 2495184627617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 586130318. -/
theorem cell16_meet : iter 39 277242736402 = iter 39 2495184627617 := by
  decide +kernel
/-- Cell 17 at j = 3672: u = 224419 + 3672*262144 = 962817187, B = 554582699794, arrivals 258/155. -/
theorem cell17_arrivals :
    iter 258 554582699794 = 1 ∧ iter 155 4991244298145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554582699794 ↔ P 4991244298145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 554582699794 ≠ iter k 4991244298145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3672: u = 93347 + 3672*524288 = 1925278883, B = 1108960636690, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1108960636690 = 1 ∧ iter 213 9980645730209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108960636690 ↔ P 9980645730209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 290099. -/
theorem cell18_meet : iter 71 1108960636690 = iter 71 9980645730209 := by
  decide +kernel
/-- Cell 28 at j = 3672: u = 409824419 + 3672*452984832 = 1663770127523, B = 958331593453330, arrivals 283/283. -/
theorem cell28_arrivals :
    iter 283 958331593453330 = 1 ∧ iter 283 8624984341079969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958331593453330 ↔ P 8624984341079969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 20032949207. -/
theorem cell28_meet : iter 52 958331593453330 = iter 52 8624984341079969 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3672: [5, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 135366418 ≠ iter k 1218297761 ∧
    iter k 4331761426 ≠ iter k 38985852833 ∧
    iter k 554582699794 ≠ iter k 4991244298145 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3672
