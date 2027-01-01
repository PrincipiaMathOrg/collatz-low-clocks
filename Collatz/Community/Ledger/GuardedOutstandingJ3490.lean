set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3490.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3490, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3490 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3490.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3490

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










/-- Cell 0 at j = 3490: u = 0 + 3490*2 = 6980, B = 4020562, arrivals 168/149. -/
theorem cell0_arrivals :
    iter 168 4020562 = 1 ∧ iter 149 36185057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4020562 ↔ P 36185057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4020562 ≠ iter k 36185057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3490: u = 1 + 3490*4 = 13961, B = 8041618, arrivals 66/169. -/
theorem cell1_arrivals :
    iter 66 8041618 = 1 ∧ iter 169 72374561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8041618 ↔ P 72374561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8041618 ≠ iter k 72374561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3490: u = 7 + 3490*8 = 27927, B = 16086034, arrivals 124/170. -/
theorem cell2_arrivals :
    iter 124 16086034 = 1 ∧ iter 170 144774305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16086034 ↔ P 144774305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16086034 = iter 169 144774305 := by
  decide +kernel
/-- Cell 3 at j = 3490: u = 11 + 3490*16 = 55851, B = 32170258, arrivals 125/114. -/
theorem cell3_arrivals :
    iter 125 32170258 = 1 ∧ iter 114 289532321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32170258 ↔ P 289532321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32170258 ≠ iter k 289532321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3490: u = 19 + 3490*32 = 111699, B = 64338706, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 64338706 = 1 ∧ iter 153 579048353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64338706 ↔ P 579048353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 41978. -/
theorem cell4_meet : iter 93 64338706 = iter 93 579048353 := by
  decide +kernel
/-- Cell 5 at j = 3490: u = 3 + 3490*64 = 223363, B = 128657170, arrivals 154/192. -/
theorem cell5_arrivals :
    iter 154 128657170 = 1 ∧ iter 192 1157914529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128657170 ↔ P 1157914529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 128657170 = iter 191 1157914529 := by
  decide +kernel
/-- Cell 6 at j = 3490: u = 99 + 3490*128 = 446819, B = 257367826, arrivals 212/166. -/
theorem cell6_arrivals :
    iter 212 257367826 = 1 ∧ iter 166 2316310433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257367826 ↔ P 2316310433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 257367826 = iter 211 2316310433 := by
  decide +kernel
/-- Cell 7 at j = 3490: u = 35 + 3490*256 = 893475, B = 514641682, arrivals 137/175. -/
theorem cell7_arrivals :
    iter 137 514641682 = 1 ∧ iter 175 4631775137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514641682 ↔ P 4631775137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 514641682 = iter 174 4631775137 := by
  decide +kernel
/-- Cell 8 at j = 3490: u = 419 + 3490*512 = 1787299, B = 1029484306, arrivals 176/92. -/
theorem cell8_arrivals :
    iter 176 1029484306 = 1 ∧ iter 92 9265358753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029484306 ↔ P 9265358753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1029484306 = iter 175 9265358753 := by
  decide +kernel
/-- Cell 9 at j = 3490: u = 675 + 3490*1024 = 3574435, B = 2058874642, arrivals 120/223. -/
theorem cell9_arrivals :
    iter 120 2058874642 = 1 ∧ iter 223 18529871777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2058874642 ↔ P 18529871777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2058874642 ≠ iter k 18529871777 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3490: u = 163 + 3490*2048 = 7147683, B = 4117065490, arrivals 178/121. -/
theorem cell10_arrivals :
    iter 178 4117065490 = 1 ∧ iter 121 37053589409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4117065490 ↔ P 37053589409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4117065490 ≠ iter k 37053589409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3490: u = 1187 + 3490*4096 = 14296227, B = 8234626834, arrivals 114/263. -/
theorem cell11_arrivals :
    iter 114 8234626834 = 1 ∧ iter 263 74111641505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8234626834 ↔ P 74111641505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8234626834 ≠ iter k 74111641505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3490: u = 7331 + 3490*8192 = 28597411, B = 16472108818, arrivals 180/161. -/
theorem cell12_arrivals :
    iter 180 16472108818 = 1 ∧ iter 161 148248979361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16472108818 ↔ P 148248979361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16472108818 ≠ iter k 148248979361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3490: u = 3235 + 3490*16384 = 57183395, B = 32937635602, arrivals 108/238. -/
theorem cell13_arrivals :
    iter 108 32937635602 = 1 ∧ iter 238 296438720417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32937635602 ↔ P 296438720417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 32937635602 = iter 237 296438720417 := by
  decide +kernel
/-- Cell 14 at j = 3490: u = 11427 + 3490*32768 = 114371747, B = 65878126354, arrivals 125/266. -/
theorem cell14_arrivals :
    iter 125 65878126354 = 1 ∧ iter 266 592903137185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65878126354 ↔ P 592903137185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65878126354 ≠ iter k 592903137185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3490: u = 27811 + 3490*131072 = 457469091, B = 263502196498, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 263502196498 = 1 ∧ iter 165 2371519768481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263502196498 ↔ P 2371519768481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 2971098002. -/
theorem cell16_meet : iter 35 263502196498 = iter 35 2371519768481 := by
  decide +kernel
/-- Cell 17 at j = 3490: u = 224419 + 3490*262144 = 915106979, B = 527101619986, arrivals 185/169. -/
theorem cell17_arrivals :
    iter 185 527101619986 = 1 ∧ iter 169 4743914579873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527101619986 ↔ P 4743914579873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 527101619986 = iter 184 4743914579873 := by
  decide +kernel
/-- Cell 18 at j = 3490: u = 93347 + 3490*524288 = 1829858467, B = 1053998477074, arrivals 121/232. -/
theorem cell18_arrivals :
    iter 121 1053998477074 = 1 ∧ iter 232 9485986293665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053998477074 ↔ P 9485986293665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1053998477074 ≠ iter k 9485986293665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3490: u = 409824419 + 3490*452984832 = 1581326888099, B = 910844287545106, arrivals 153/248. -/
theorem cell28_arrivals :
    iter 153 910844287545106 = 1 ∧ iter 248 8197598587905953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910844287545106 ↔ P 8197598587905953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 910844287545106 ≠ iter k 8197598587905953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3490: [0, 1, 3, 9, 10, 11, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4020562 ≠ iter k 36185057 ∧
    iter k 8041618 ≠ iter k 72374561 ∧
    iter k 32170258 ≠ iter k 289532321 ∧
    iter k 2058874642 ≠ iter k 18529871777 ∧
    iter k 4117065490 ≠ iter k 37053589409 ∧
    iter k 8234626834 ≠ iter k 74111641505 ∧
    iter k 16472108818 ≠ iter k 148248979361 ∧
    iter k 65878126354 ≠ iter k 592903137185 ∧
    iter k 1053998477074 ≠ iter k 9485986293665 ∧
    iter k 910844287545106 ≠ iter k 8197598587905953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3490
