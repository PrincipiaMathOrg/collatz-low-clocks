set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1084.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1084, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1084 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1084.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1084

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










/-- Cell 0 at j = 1084: u = 0 + 1084*2 = 2168, B = 1248850, arrivals 106/76. -/
theorem cell0_arrivals :
    iter 106 1248850 = 1 ∧ iter 76 11239649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248850 ↔ P 11239649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1248850 = iter 105 11239649 := by
  decide +kernel
/-- Cell 1 at j = 1084: u = 1 + 1084*4 = 4337, B = 2498194, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2498194 = 1 ∧ iter 77 22483745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2498194 ↔ P 22483745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 31691. -/
theorem cell1_meet : iter 38 2498194 = iter 38 22483745 := by
  decide +kernel
/-- Cell 2 at j = 1084: u = 7 + 1084*8 = 8679, B = 4999186, arrivals 108/78. -/
theorem cell2_arrivals :
    iter 108 4999186 = 1 ∧ iter 78 44992673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4999186 ↔ P 44992673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4999186 = iter 107 44992673 := by
  decide +kernel
/-- Cell 3 at j = 1084: u = 11 + 1084*16 = 17355, B = 9996562, arrivals 182/182. -/
theorem cell3_arrivals :
    iter 182 9996562 = 1 ∧ iter 182 89969057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9996562 ↔ P 89969057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 3098. -/
theorem cell3_meet : iter 102 9996562 = iter 102 89969057 := by
  decide +kernel
/-- Cell 4 at j = 1084: u = 19 + 1084*32 = 34707, B = 19991314, arrivals 83/110. -/
theorem cell4_arrivals :
    iter 83 19991314 = 1 ∧ iter 110 179921825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19991314 ↔ P 179921825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19991314 ≠ iter k 179921825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1084: u = 3 + 1084*64 = 69379, B = 39962386, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 39962386 = 1 ∧ iter 100 359661473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39962386 ↔ P 359661473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 24332015. -/
theorem cell5_meet : iter 34 39962386 = iter 34 359661473 := by
  decide +kernel
/-- Cell 6 at j = 1084: u = 99 + 1084*128 = 138851, B = 79978258, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 79978258 = 1 ∧ iter 185 719804321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79978258 ↔ P 719804321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 5066840. -/
theorem cell6_meet : iter 23 79978258 = iter 23 719804321 := by
  decide +kernel
/-- Cell 7 at j = 1084: u = 35 + 1084*256 = 277539, B = 159862546, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 159862546 = 1 ∧ iter 148 1438762913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159862546 ↔ P 1438762913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16004306. -/
theorem cell7_meet : iter 16 159862546 = iter 16 1438762913 := by
  decide +kernel
/-- Cell 8 at j = 1084: u = 419 + 1084*512 = 555427, B = 319926034, arrivals 84/87. -/
theorem cell8_arrivals :
    iter 84 319926034 = 1 ∧ iter 87 2879334305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319926034 ↔ P 2879334305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 319926034 ≠ iter k 2879334305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1084: u = 675 + 1084*1024 = 1110691, B = 639758098, arrivals 85/131. -/
theorem cell9_arrivals :
    iter 85 639758098 = 1 ∧ iter 131 5757822881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639758098 ↔ P 5757822881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 639758098 = iter 130 5757822881 := by
  decide +kernel
/-- Cell 10 at j = 1084: u = 163 + 1084*2048 = 2220195, B = 1278832402, arrivals 116/200. -/
theorem cell10_arrivals :
    iter 116 1278832402 = 1 ∧ iter 200 11509491617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1278832402 ↔ P 11509491617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 1278832402 = iter 199 11509491617 := by
  decide +kernel
/-- Cell 11 at j = 1084: u = 1187 + 1084*4096 = 4441251, B = 2558160658, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 2558160658 = 1 ∧ iter 101 23023445921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2558160658 ↔ P 23023445921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 20258300. -/
theorem cell11_meet : iter 26 2558160658 = iter 26 23023445921 := by
  decide +kernel
/-- Cell 12 at j = 1084: u = 7331 + 1084*8192 = 8887459, B = 5119176466, arrivals 118/156. -/
theorem cell12_arrivals :
    iter 118 5119176466 = 1 ∧ iter 156 46072588193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5119176466 ↔ P 46072588193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 5119176466 = iter 155 46072588193 := by
  decide +kernel
/-- Cell 13 at j = 1084: u = 3235 + 1084*16384 = 17763491, B = 10231770898, arrivals 192/230. -/
theorem cell13_arrivals :
    iter 192 10231770898 = 1 ∧ iter 230 92085938081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10231770898 ↔ P 92085938081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 10231770898 = iter 229 92085938081 := by
  decide +kernel
/-- Cell 14 at j = 1084: u = 11427 + 1084*32768 = 35531939, B = 20466396946, arrivals 231/231. -/
theorem cell14_arrivals :
    iter 231 20466396946 = 1 ∧ iter 231 184197572513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20466396946 ↔ P 184197572513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 461534456. -/
theorem cell14_meet : iter 34 20466396946 = iter 34 184197572513 := by
  decide +kernel
/-- Cell 16 at j = 1084: u = 27811 + 1084*131072 = 142109859, B = 81855278866, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 81855278866 = 1 ∧ iter 168 736697509793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81855278866 ↔ P 736697509793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 101, value 2576. -/
theorem cell16_meet : iter 101 81855278866 = iter 101 736697509793 := by
  decide +kernel
/-- Cell 17 at j = 1084: u = 224419 + 1084*262144 = 284388515, B = 163807784722, arrivals 158/161. -/
theorem cell17_arrivals :
    iter 158 163807784722 = 1 ∧ iter 161 1474270062497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163807784722 ↔ P 1474270062497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 163807784722 ≠ iter k 1474270062497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1084: u = 93347 + 1084*524288 = 568421539, B = 327410806546, arrivals 170/292. -/
theorem cell18_arrivals :
    iter 170 327410806546 = 1 ∧ iter 292 2946697258913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327410806546 ↔ P 2946697258913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 291, value 2. -/
theorem cell18_meet : iter 291 327410806546 = iter 291 2946697258913 := by
  decide +kernel
/-- Cell 28 at j = 1084: u = 409824419 + 1084*452984832 = 491445382307, B = 283072540208914, arrivals 221/324. -/
theorem cell28_arrivals :
    iter 221 283072540208914 = 1 ∧ iter 324 2547652861880225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283072540208914 ↔ P 2547652861880225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 283072540208914 ≠ iter k 2547652861880225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1084: [4, 8, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19991314 ≠ iter k 179921825 ∧
    iter k 319926034 ≠ iter k 2879334305 ∧
    iter k 163807784722 ≠ iter k 1474270062497 ∧
    iter k 283072540208914 ≠ iter k 2547652861880225 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1084
