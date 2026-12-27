set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3203.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3203, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3203 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3203.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3203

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










/-- Cell 0 at j = 3203: u = 0 + 3203*2 = 6406, B = 3689938, arrivals 152/133. -/
theorem cell0_arrivals :
    iter 152 3689938 = 1 ∧ iter 133 33209441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3689938 ↔ P 33209441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3689938 ≠ iter k 33209441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3203: u = 1 + 3203*4 = 12813, B = 7380370, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7380370 = 1 ∧ iter 134 66423329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7380370 ↔ P 66423329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 68, value 47. -/
theorem cell1_meet : iter 68 7380370 = iter 68 66423329 := by
  decide +kernel
/-- Cell 2 at j = 3203: u = 7 + 3203*8 = 25631, B = 14763538, arrivals 135/219. -/
theorem cell2_arrivals :
    iter 135 14763538 = 1 ∧ iter 219 132871841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14763538 ↔ P 132871841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 218, value 2. -/
theorem cell2_meet : iter 218 14763538 = iter 218 132871841 := by
  decide +kernel
/-- Cell 3 at j = 3203: u = 11 + 3203*16 = 51259, B = 29525266, arrivals 112/163. -/
theorem cell3_arrivals :
    iter 112 29525266 = 1 ∧ iter 163 265727393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29525266 ↔ P 265727393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29525266 ≠ iter k 265727393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3203: u = 19 + 3203*32 = 102515, B = 59048722, arrivals 91/194. -/
theorem cell4_arrivals :
    iter 91 59048722 = 1 ∧ iter 194 531438497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59048722 ↔ P 531438497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59048722 ≠ iter k 531438497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3203: u = 3 + 3203*64 = 204995, B = 118077202, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 118077202 = 1 ∧ iter 149 1062694817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118077202 ↔ P 1062694817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 10982. -/
theorem cell5_meet : iter 118 118077202 = iter 118 1062694817 := by
  decide +kernel
/-- Cell 6 at j = 3203: u = 99 + 3203*128 = 410083, B = 236207890, arrivals 93/158. -/
theorem cell6_arrivals :
    iter 93 236207890 = 1 ∧ iter 158 2125871009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236207890 ↔ P 2125871009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 236207890 ≠ iter k 2125871009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3203: u = 35 + 3203*256 = 820003, B = 472321810, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 472321810 = 1 ∧ iter 102 4250896289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472321810 ↔ P 4250896289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 28403345. -/
theorem cell7_meet : iter 31 472321810 = iter 31 4250896289 := by
  decide +kernel
/-- Cell 8 at j = 3203: u = 419 + 3203*512 = 1640355, B = 944844562, arrivals 68/206. -/
theorem cell8_arrivals :
    iter 68 944844562 = 1 ∧ iter 206 8503601057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944844562 ↔ P 8503601057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 944844562 = iter 205 8503601057 := by
  decide +kernel
/-- Cell 9 at j = 3203: u = 675 + 3203*1024 = 3280547, B = 1889595154, arrivals 161/150. -/
theorem cell9_arrivals :
    iter 161 1889595154 = 1 ∧ iter 150 17006356385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1889595154 ↔ P 17006356385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1889595154 ≠ iter k 17006356385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3203: u = 163 + 3203*2048 = 6559907, B = 3778506514, arrivals 154/119. -/
theorem cell10_arrivals :
    iter 154 3778506514 = 1 ∧ iter 119 34006558625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3778506514 ↔ P 34006558625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3778506514 ≠ iter k 34006558625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3203: u = 1187 + 3203*4096 = 13120675, B = 7557508882, arrivals 144/193. -/
theorem cell11_arrivals :
    iter 144 7557508882 = 1 ∧ iter 193 68017579937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7557508882 ↔ P 68017579937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7557508882 ≠ iter k 68017579937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3203: u = 7331 + 3203*8192 = 26246307, B = 15117872914, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 15117872914 = 1 ∧ iter 121 136060856225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15117872914 ↔ P 136060856225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 46, value 60676568. -/
theorem cell12_meet : iter 46 15117872914 = iter 46 136060856225 := by
  decide +kernel
/-- Cell 13 at j = 3203: u = 3235 + 3203*16384 = 52481187, B = 30229163794, arrivals 122/154. -/
theorem cell13_arrivals :
    iter 122 30229163794 = 1 ∧ iter 154 272062474145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30229163794 ↔ P 272062474145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30229163794 = iter 153 272062474145 := by
  decide +kernel
/-- Cell 14 at j = 3203: u = 11427 + 3203*32768 = 104967331, B = 60461182738, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 60461182738 = 1 ∧ iter 166 544150644641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60461182738 ↔ P 544150644641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 15977936. -/
theorem cell14_meet : iter 42 60461182738 = iter 42 544150644641 := by
  decide +kernel
/-- Cell 16 at j = 3203: u = 27811 + 3203*131072 = 419851427, B = 241834422034, arrivals 244/244. -/
theorem cell16_arrivals :
    iter 244 241834422034 = 1 ∧ iter 244 2176509798305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241834422034 ↔ P 2176509798305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 12796238. -/
theorem cell16_meet : iter 57 241834422034 = iter 57 2176509798305 := by
  decide +kernel
/-- Cell 17 at j = 3203: u = 224419 + 3203*262144 = 839871651, B = 483766071058, arrivals 196/299. -/
theorem cell17_arrivals :
    iter 196 483766071058 = 1 ∧ iter 299 4353894639521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483766071058 ↔ P 4353894639521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 483766071058 ≠ iter k 4353894639521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3203: u = 93347 + 3203*524288 = 1679387811, B = 967327379218, arrivals 227/227. -/
theorem cell18_arrivals :
    iter 227 967327379218 = 1 ∧ iter 227 8705946412961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967327379218 ↔ P 8705946412961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 43776047. -/
theorem cell18_meet : iter 81 967327379218 = iter 81 8705946412961 := by
  decide +kernel
/-- Cell 28 at j = 3203: u = 409824419 + 3203*452984832 = 1451320241315, B = 835960458997522, arrivals 202/216. -/
theorem cell28_arrivals :
    iter 202 835960458997522 = 1 ∧ iter 216 7523644130977697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835960458997522 ↔ P 7523644130977697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 835960458997522 = iter 215 7523644130977697 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3203: [0, 3, 4, 6, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3689938 ≠ iter k 33209441 ∧
    iter k 29525266 ≠ iter k 265727393 ∧
    iter k 59048722 ≠ iter k 531438497 ∧
    iter k 236207890 ≠ iter k 2125871009 ∧
    iter k 1889595154 ≠ iter k 17006356385 ∧
    iter k 3778506514 ≠ iter k 34006558625 ∧
    iter k 7557508882 ≠ iter k 68017579937 ∧
    iter k 483766071058 ≠ iter k 4353894639521 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3203
