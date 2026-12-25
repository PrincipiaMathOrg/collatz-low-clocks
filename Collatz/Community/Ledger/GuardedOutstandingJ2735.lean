set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2735.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2735, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2735 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2735.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2735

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










/-- Cell 0 at j = 2735: u = 0 + 2735*2 = 5470, B = 3150802, arrivals 85/63. -/
theorem cell0_arrivals :
    iter 85 3150802 = 1 ∧ iter 63 28357217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3150802 ↔ P 28357217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 3150802 = iter 84 28357217 := by
  decide +kernel
/-- Cell 1 at j = 2735: u = 1 + 2735*4 = 10941, B = 6302098, arrivals 64/91. -/
theorem cell1_arrivals :
    iter 64 6302098 = 1 ∧ iter 91 56718881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6302098 ↔ P 56718881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6302098 ≠ iter k 56718881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2735: u = 7 + 2735*8 = 21887, B = 12606994, arrivals 87/87. -/
theorem cell2_arrivals :
    iter 87 12606994 = 1 ∧ iter 87 113462945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12606994 ↔ P 113462945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 852896. -/
theorem cell2_meet : iter 34 12606994 = iter 34 113462945 := by
  decide +kernel
/-- Cell 3 at j = 2735: u = 11 + 2735*16 = 43771, B = 25212178, arrivals 66/66. -/
theorem cell3_arrivals :
    iter 66 25212178 = 1 ∧ iter 66 226909601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25212178 ↔ P 226909601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 199658. -/
theorem cell3_meet : iter 26 25212178 = iter 26 226909601 := by
  decide +kernel
/-- Cell 4 at j = 2735: u = 19 + 2735*32 = 87539, B = 50422546, arrivals 67/113. -/
theorem cell4_arrivals :
    iter 67 50422546 = 1 ∧ iter 113 453802913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50422546 ↔ P 453802913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 50422546 = iter 112 453802913 := by
  decide +kernel
/-- Cell 5 at j = 2735: u = 3 + 2735*64 = 175043, B = 100824850, arrivals 179/174. -/
theorem cell5_arrivals :
    iter 179 100824850 = 1 ∧ iter 174 907423649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100824850 ↔ P 907423649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100824850 ≠ iter k 907423649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2735: u = 99 + 2735*128 = 350179, B = 201703186, arrivals 180/153. -/
theorem cell6_arrivals :
    iter 180 201703186 = 1 ∧ iter 153 1815328673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201703186 ↔ P 1815328673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 201703186 ≠ iter k 1815328673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2735: u = 35 + 2735*256 = 700195, B = 403312402, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 403312402 = 1 ∧ iter 176 3629811617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403312402 ↔ P 3629811617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 90847757. -/
theorem cell7_meet : iter 18 403312402 = iter 18 3629811617 := by
  decide +kernel
/-- Cell 8 at j = 2735: u = 419 + 2735*512 = 1400739, B = 806825746, arrivals 155/177. -/
theorem cell8_arrivals :
    iter 155 806825746 = 1 ∧ iter 177 7261431713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806825746 ↔ P 7261431713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 806825746 = iter 176 7261431713 := by
  decide +kernel
/-- Cell 9 at j = 2735: u = 675 + 2735*1024 = 2801315, B = 1613557522, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1613557522 = 1 ∧ iter 94 14522017697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1613557522 ↔ P 14522017697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 341516. -/
theorem cell9_meet : iter 55 1613557522 = iter 55 14522017697 := by
  decide +kernel
/-- Cell 10 at j = 2735: u = 163 + 2735*2048 = 5601443, B = 3226431250, arrivals 157/179. -/
theorem cell10_arrivals :
    iter 157 3226431250 = 1 ∧ iter 179 29037881249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3226431250 ↔ P 29037881249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 3226431250 = iter 178 29037881249 := by
  decide +kernel
/-- Cell 11 at j = 2735: u = 1187 + 2735*4096 = 11203747, B = 6453358354, arrivals 120/185. -/
theorem cell11_arrivals :
    iter 120 6453358354 = 1 ∧ iter 185 58080225185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6453358354 ↔ P 58080225185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6453358354 ≠ iter k 58080225185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2735: u = 7331 + 2735*8192 = 22412451, B = 12909571858, arrivals 121/243. -/
theorem cell12_arrivals :
    iter 121 12909571858 = 1 ∧ iter 243 116186146721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12909571858 ↔ P 116186146721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 12909571858 = iter 242 116186146721 := by
  decide +kernel
/-- Cell 13 at j = 2735: u = 3235 + 2735*16384 = 44813475, B = 25812561682, arrivals 122/160. -/
theorem cell13_arrivals :
    iter 122 25812561682 = 1 ∧ iter 160 232313055137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25812561682 ↔ P 232313055137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 25812561682 = iter 159 232313055137 := by
  decide +kernel
/-- Cell 14 at j = 2735: u = 11427 + 2735*32768 = 89631907, B = 51627978514, arrivals 161/226. -/
theorem cell14_arrivals :
    iter 161 51627978514 = 1 ∧ iter 226 464651806625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51627978514 ↔ P 464651806625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51627978514 ≠ iter k 464651806625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2735: u = 27811 + 2735*131072 = 358509731, B = 206501605138, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 206501605138 = 1 ∧ iter 163 1858514446241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206501605138 ↔ P 1858514446241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 182. -/
theorem cell16_meet : iter 103 206501605138 = iter 103 1858514446241 := by
  decide +kernel
/-- Cell 17 at j = 2735: u = 224419 + 2735*262144 = 717188259, B = 413100437266, arrivals 256/256. -/
theorem cell17_arrivals :
    iter 256 413100437266 = 1 ∧ iter 256 3717903935393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413100437266 ↔ P 3717903935393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 60, value 221317022. -/
theorem cell17_meet : iter 60 413100437266 = iter 60 3717903935393 := by
  decide +kernel
/-- Cell 18 at j = 2735: u = 93347 + 2735*524288 = 1434021027, B = 825996111634, arrivals 184/103. -/
theorem cell18_arrivals :
    iter 184 825996111634 = 1 ∧ iter 103 7433965004705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825996111634 ↔ P 7433965004705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 825996111634 ≠ iter k 7433965004705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2735: u = 409824419 + 2735*452984832 = 1239323339939, B = 713850243804946, arrivals 197/254. -/
theorem cell28_arrivals :
    iter 197 713850243804946 = 1 ∧ iter 254 6424652194244513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713850243804946 ↔ P 6424652194244513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 713850243804946 ≠ iter k 6424652194244513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2735: [1, 5, 6, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6302098 ≠ iter k 56718881 ∧
    iter k 100824850 ≠ iter k 907423649 ∧
    iter k 201703186 ≠ iter k 1815328673 ∧
    iter k 6453358354 ≠ iter k 58080225185 ∧
    iter k 51627978514 ≠ iter k 464651806625 ∧
    iter k 825996111634 ≠ iter k 7433965004705 ∧
    iter k 713850243804946 ≠ iter k 6424652194244513 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2735
