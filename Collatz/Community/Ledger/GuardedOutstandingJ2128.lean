set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2128.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2128, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2128 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2128.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2128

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










/-- Cell 0 at j = 2128: u = 0 + 2128*2 = 4256, B = 2451538, arrivals 77/142. -/
theorem cell0_arrivals :
    iter 77 2451538 = 1 ∧ iter 142 22063841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2451538 ↔ P 22063841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2451538 ≠ iter k 22063841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2128: u = 1 + 2128*4 = 8513, B = 4903570, arrivals 219/135. -/
theorem cell1_arrivals :
    iter 219 4903570 = 1 ∧ iter 135 44132129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4903570 ↔ P 44132129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 218, value 2. -/
theorem cell1_meet : iter 218 4903570 = iter 218 44132129 := by
  decide +kernel
/-- Cell 2 at j = 2128: u = 7 + 2128*8 = 17031, B = 9809938, arrivals 71/71. -/
theorem cell2_arrivals :
    iter 71 9809938 = 1 ∧ iter 71 88289441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9809938 ↔ P 88289441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 110612. -/
theorem cell2_meet : iter 35 9809938 = iter 35 88289441 := by
  decide +kernel
/-- Cell 3 at j = 2128: u = 11 + 2128*16 = 34059, B = 19618066, arrivals 99/118. -/
theorem cell3_arrivals :
    iter 99 19618066 = 1 ∧ iter 118 176562593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19618066 ↔ P 176562593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19618066 ≠ iter k 176562593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2128: u = 19 + 2128*32 = 68115, B = 39234322, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 39234322 = 1 ∧ iter 100 353108897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39234322 ↔ P 353108897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 2796302. -/
theorem cell4_meet : iter 26 39234322 = iter 26 353108897 := by
  decide +kernel
/-- Cell 5 at j = 2128: u = 3 + 2128*64 = 136195, B = 78448402, arrivals 139/147. -/
theorem cell5_arrivals :
    iter 139 78448402 = 1 ∧ iter 147 706035617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78448402 ↔ P 706035617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 78448402 = iter 146 706035617 := by
  decide +kernel
/-- Cell 6 at j = 2128: u = 99 + 2128*128 = 272483, B = 156950290, arrivals 205/178. -/
theorem cell6_arrivals :
    iter 205 156950290 = 1 ∧ iter 178 1412552609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156950290 ↔ P 1412552609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 156950290 ≠ iter k 1412552609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2128: u = 35 + 2128*256 = 544803, B = 313806610, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 313806610 = 1 ∧ iter 141 2824259489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313806610 ↔ P 2824259489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31416095. -/
theorem cell7_meet : iter 16 313806610 = iter 16 2824259489 := by
  decide +kernel
/-- Cell 8 at j = 2128: u = 419 + 2128*512 = 1089955, B = 627814162, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 627814162 = 1 ∧ iter 180 5650327457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627814162 ↔ P 5650327457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 47139230. -/
theorem cell8_meet : iter 18 627814162 = iter 18 5650327457 := by
  decide +kernel
/-- Cell 9 at j = 2128: u = 675 + 2128*1024 = 2179747, B = 1255534354, arrivals 105/181. -/
theorem cell9_arrivals :
    iter 105 1255534354 = 1 ∧ iter 181 11299809185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255534354 ↔ P 11299809185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1255534354 = iter 180 11299809185 := by
  decide +kernel
/-- Cell 10 at j = 2128: u = 163 + 2128*2048 = 4358307, B = 2510384914, arrivals 144/152. -/
theorem cell10_arrivals :
    iter 144 2510384914 = 1 ∧ iter 152 22593464225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2510384914 ↔ P 22593464225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2510384914 = iter 151 22593464225 := by
  decide +kernel
/-- Cell 11 at j = 2128: u = 1187 + 2128*4096 = 8717475, B = 5021265682, arrivals 229/164. -/
theorem cell11_arrivals :
    iter 229 5021265682 = 1 ∧ iter 164 45191391137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5021265682 ↔ P 45191391137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5021265682 ≠ iter k 45191391137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2128: u = 7331 + 2128*8192 = 17439907, B = 10045386514, arrivals 146/127. -/
theorem cell12_arrivals :
    iter 146 10045386514 = 1 ∧ iter 127 90408478625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10045386514 ↔ P 90408478625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10045386514 ≠ iter k 90408478625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2128: u = 3235 + 2128*16384 = 34868387, B = 20084190994, arrivals 185/158. -/
theorem cell13_arrivals :
    iter 185 20084190994 = 1 ∧ iter 158 180757718945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20084190994 ↔ P 180757718945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20084190994 ≠ iter k 180757718945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2128: u = 11427 + 2128*32768 = 69741731, B = 40171237138, arrivals 129/205. -/
theorem cell14_arrivals :
    iter 129 40171237138 = 1 ∧ iter 205 361541134241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40171237138 ↔ P 361541134241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 40171237138 = iter 204 361541134241 := by
  decide +kernel
/-- Cell 16 at j = 2128: u = 27811 + 2128*131072 = 278949027, B = 160674639634, arrivals 196/150. -/
theorem cell16_arrivals :
    iter 196 160674639634 = 1 ∧ iter 150 1446071756705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160674639634 ↔ P 1446071756705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 160674639634 = iter 195 1446071756705 := by
  decide +kernel
/-- Cell 17 at j = 2128: u = 224419 + 2128*262144 = 558066851, B = 321446506258, arrivals 113/189. -/
theorem cell17_arrivals :
    iter 113 321446506258 = 1 ∧ iter 189 2893018556321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321446506258 ↔ P 2893018556321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 321446506258 = iter 188 2893018556321 := by
  decide +kernel
/-- Cell 18 at j = 2128: u = 93347 + 2128*524288 = 1115778211, B = 642688249618, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 642688249618 = 1 ∧ iter 160 5784194246561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642688249618 ↔ P 5784194246561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 111, value 43193. -/
theorem cell18_meet : iter 111 642688249618 = iter 111 5784194246561 := by
  decide +kernel
/-- Cell 28 at j = 2128: u = 409824419 + 2128*452984832 = 964361546915, B = 555472251023122, arrivals 306/157. -/
theorem cell28_arrivals :
    iter 306 555472251023122 = 1 ∧ iter 157 4999250259208097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555472251023122 ↔ P 4999250259208097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 555472251023122 ≠ iter k 4999250259208097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2128: [0, 3, 6, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2451538 ≠ iter k 22063841 ∧
    iter k 19618066 ≠ iter k 176562593 ∧
    iter k 156950290 ≠ iter k 1412552609 ∧
    iter k 5021265682 ≠ iter k 45191391137 ∧
    iter k 10045386514 ≠ iter k 90408478625 ∧
    iter k 20084190994 ≠ iter k 180757718945 ∧
    iter k 555472251023122 ≠ iter k 4999250259208097 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2128
