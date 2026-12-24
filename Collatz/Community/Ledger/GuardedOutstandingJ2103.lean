set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2103.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2103, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2103 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2103.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2103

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










/-- Cell 0 at j = 2103: u = 0 + 2103*2 = 4206, B = 2422738, arrivals 153/153. -/
theorem cell0_arrivals :
    iter 153 2422738 = 1 ∧ iter 153 21804641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2422738 ↔ P 21804641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 92198. -/
theorem cell0_meet : iter 38 2422738 = iter 38 21804641 := by
  decide +kernel
/-- Cell 1 at j = 2103: u = 1 + 2103*4 = 8413, B = 4845970, arrivals 78/154. -/
theorem cell1_arrivals :
    iter 78 4845970 = 1 ∧ iter 154 43613729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4845970 ↔ P 43613729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4845970 = iter 153 43613729 := by
  decide +kernel
/-- Cell 2 at j = 2103: u = 7 + 2103*8 = 16831, B = 9694738, arrivals 109/79. -/
theorem cell2_arrivals :
    iter 109 9694738 = 1 ∧ iter 79 87252641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9694738 ↔ P 87252641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 9694738 = iter 108 87252641 := by
  decide +kernel
/-- Cell 3 at j = 2103: u = 11 + 2103*16 = 33659, B = 19387666, arrivals 72/213. -/
theorem cell3_arrivals :
    iter 72 19387666 = 1 ∧ iter 213 174488993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19387666 ↔ P 174488993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19387666 ≠ iter k 174488993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2103: u = 19 + 2103*32 = 67315, B = 38773522, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 38773522 = 1 ∧ iter 100 348961697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38773522 ↔ P 348961697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 460577. -/
theorem cell4_meet : iter 27 38773522 = iter 27 348961697 := by
  decide +kernel
/-- Cell 5 at j = 2103: u = 3 + 2103*64 = 134595, B = 77526802, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 77526802 = 1 ∧ iter 112 697741217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77526802 ↔ P 697741217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 47, value 466742. -/
theorem cell5_meet : iter 47 77526802 = iter 47 697741217 := by
  decide +kernel
/-- Cell 6 at j = 2103: u = 99 + 2103*128 = 269283, B = 155107090, arrivals 224/113. -/
theorem cell6_arrivals :
    iter 224 155107090 = 1 ∧ iter 113 1395963809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155107090 ↔ P 1395963809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 155107090 ≠ iter k 1395963809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2103: u = 35 + 2103*256 = 538403, B = 310120210, arrivals 171/136. -/
theorem cell7_arrivals :
    iter 171 310120210 = 1 ∧ iter 136 2791081889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310120210 ↔ P 2791081889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 310120210 ≠ iter k 2791081889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2103: u = 419 + 2103*512 = 1077155, B = 620441362, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 620441362 = 1 ∧ iter 115 5583972257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620441362 ↔ P 5583972257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 19653320. -/
theorem cell8_meet : iter 24 620441362 = iter 24 5583972257 := by
  decide +kernel
/-- Cell 9 at j = 2103: u = 675 + 2103*1024 = 2154147, B = 1240788754, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1240788754 = 1 ∧ iter 116 11167098785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240788754 ↔ P 11167098785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 13101221. -/
theorem cell9_meet : iter 24 1240788754 = iter 24 11167098785 := by
  decide +kernel
/-- Cell 10 at j = 2103: u = 163 + 2103*2048 = 4307107, B = 2480893714, arrivals 163/247. -/
theorem cell10_arrivals :
    iter 163 2480893714 = 1 ∧ iter 247 22328043425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2480893714 ↔ P 22328043425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 246, value 2. -/
theorem cell10_meet : iter 246 2480893714 = iter 246 22328043425 := by
  decide +kernel
/-- Cell 11 at j = 2103: u = 1187 + 2103*4096 = 8615075, B = 4962283282, arrivals 145/240. -/
theorem cell11_arrivals :
    iter 145 4962283282 = 1 ∧ iter 240 44660549537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4962283282 ↔ P 44660549537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4962283282 ≠ iter k 44660549537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2103: u = 7331 + 2103*8192 = 17235107, B = 9927421714, arrivals 268/268. -/
theorem cell12_arrivals :
    iter 268 9927421714 = 1 ∧ iter 268 89346795425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9927421714 ↔ P 89346795425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 18910505. -/
theorem cell12_meet : iter 55 9927421714 = iter 55 89346795425 := by
  decide +kernel
/-- Cell 13 at j = 2103: u = 3235 + 2103*16384 = 34458787, B = 19848261394, arrivals 120/120. -/
theorem cell13_arrivals :
    iter 120 19848261394 = 1 ∧ iter 120 178634352545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19848261394 ↔ P 178634352545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 33607529. -/
theorem cell13_meet : iter 52 19848261394 = iter 52 178634352545 := by
  decide +kernel
/-- Cell 14 at j = 2103: u = 11427 + 2103*32768 = 68922531, B = 39699377938, arrivals 167/159. -/
theorem cell14_arrivals :
    iter 167 39699377938 = 1 ∧ iter 159 357294401441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39699377938 ↔ P 357294401441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 39699377938 = iter 166 357294401441 := by
  decide +kernel
/-- Cell 16 at j = 2103: u = 27811 + 2103*131072 = 275672227, B = 158787202834, arrivals 207/131. -/
theorem cell16_arrivals :
    iter 207 158787202834 = 1 ∧ iter 131 1429084825505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158787202834 ↔ P 1429084825505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 158787202834 = iter 206 1429084825505 := by
  decide +kernel
/-- Cell 17 at j = 2103: u = 224419 + 2103*262144 = 551513251, B = 317671632658, arrivals 146/146. -/
theorem cell17_arrivals :
    iter 146 317671632658 = 1 ∧ iter 146 2859044693921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317671632658 ↔ P 2859044693921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 60, value 6303386. -/
theorem cell17_meet : iter 60 317671632658 = iter 60 2859044693921 := by
  decide +kernel
/-- Cell 18 at j = 2103: u = 93347 + 2103*524288 = 1102671011, B = 635138502418, arrivals 125/152. -/
theorem cell18_arrivals :
    iter 125 635138502418 = 1 ∧ iter 152 5716246521761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635138502418 ↔ P 5716246521761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 635138502418 ≠ iter k 5716246521761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2103: u = 409824419 + 2103*452984832 = 953036926115, B = 548949269442322, arrivals 298/298. -/
theorem cell28_arrivals :
    iter 298 548949269442322 = 1 ∧ iter 298 4940543424980897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548949269442322 ↔ P 4940543424980897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 96713026508. -/
theorem cell28_meet : iter 41 548949269442322 = iter 41 4940543424980897 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2103: [3, 6, 7, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19387666 ≠ iter k 174488993 ∧
    iter k 155107090 ≠ iter k 1395963809 ∧
    iter k 310120210 ≠ iter k 2791081889 ∧
    iter k 4962283282 ≠ iter k 44660549537 ∧
    iter k 635138502418 ≠ iter k 5716246521761 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2103
