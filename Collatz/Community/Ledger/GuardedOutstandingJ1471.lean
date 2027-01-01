set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1471.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1471, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1471 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1471.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1471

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










/-- Cell 0 at j = 1471: u = 0 + 1471*2 = 2942, B = 1694674, arrivals 59/162. -/
theorem cell0_arrivals :
    iter 59 1694674 = 1 ∧ iter 162 15252065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1694674 ↔ P 15252065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1694674 ≠ iter k 15252065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1471: u = 1 + 1471*4 = 5885, B = 3389842, arrivals 117/106. -/
theorem cell1_arrivals :
    iter 117 3389842 = 1 ∧ iter 106 30508577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3389842 ↔ P 30508577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3389842 ≠ iter k 30508577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1471: u = 7 + 1471*8 = 11775, B = 6782482, arrivals 164/91. -/
theorem cell2_arrivals :
    iter 164 6782482 = 1 ∧ iter 91 61042337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6782482 ↔ P 61042337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6782482 ≠ iter k 61042337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1471: u = 11 + 1471*16 = 23547, B = 13563154, arrivals 108/149. -/
theorem cell3_arrivals :
    iter 108 13563154 = 1 ∧ iter 149 122068385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13563154 ↔ P 122068385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13563154 ≠ iter k 122068385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1471: u = 19 + 1471*32 = 47091, B = 27124498, arrivals 109/109. -/
theorem cell4_arrivals :
    iter 109 27124498 = 1 ∧ iter 109 244120481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27124498 ↔ P 244120481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 767. -/
theorem cell4_meet : iter 69 27124498 = iter 69 244120481 := by
  decide +kernel
/-- Cell 5 at j = 1471: u = 3 + 1471*64 = 94147, B = 54228754, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 54228754 = 1 ∧ iter 110 488058785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54228754 ↔ P 488058785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 86, value 692. -/
theorem cell5_meet : iter 86 54228754 = iter 86 488058785 := by
  decide +kernel
/-- Cell 6 at j = 1471: u = 99 + 1471*128 = 188387, B = 108510994, arrivals 225/160. -/
theorem cell6_arrivals :
    iter 225 108510994 = 1 ∧ iter 160 976598945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108510994 ↔ P 976598945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108510994 ≠ iter k 976598945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1471: u = 35 + 1471*256 = 376611, B = 216928018, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 216928018 = 1 ∧ iter 169 1952352161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216928018 ↔ P 1952352161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 48863918. -/
theorem cell7_meet : iter 18 216928018 = iter 18 1952352161 := by
  decide +kernel
/-- Cell 8 at j = 1471: u = 419 + 1471*512 = 753571, B = 434056978, arrivals 151/132. -/
theorem cell8_arrivals :
    iter 151 434056978 = 1 ∧ iter 132 3906512801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434056978 ↔ P 3906512801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 434056978 ≠ iter k 3906512801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1471: u = 675 + 1471*1024 = 1506979, B = 868019986, arrivals 171/236. -/
theorem cell9_arrivals :
    iter 171 868019986 = 1 ∧ iter 236 7812179873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868019986 ↔ P 7812179873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 868019986 ≠ iter k 7812179873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1471: u = 163 + 1471*2048 = 3012771, B = 1735356178, arrivals 172/115. -/
theorem cell10_arrivals :
    iter 172 1735356178 = 1 ∧ iter 115 15618205601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1735356178 ↔ P 15618205601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1735356178 ≠ iter k 15618205601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1471: u = 1187 + 1471*4096 = 6026403, B = 3471208210, arrivals 154/295. -/
theorem cell11_arrivals :
    iter 154 3471208210 = 1 ∧ iter 295 31240873889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3471208210 ↔ P 31240873889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3471208210 ≠ iter k 31240873889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1471: u = 7331 + 1471*8192 = 12057763, B = 6945271570, arrivals 101/193. -/
theorem cell12_arrivals :
    iter 101 6945271570 = 1 ∧ iter 193 62507444129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6945271570 ↔ P 62507444129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 6945271570 = iter 192 62507444129 := by
  decide +kernel
/-- Cell 13 at j = 1471: u = 3235 + 1471*16384 = 24104099, B = 13883961106, arrivals 175/175. -/
theorem cell13_arrivals :
    iter 175 13883961106 = 1 ∧ iter 175 124955649953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13883961106 ↔ P 124955649953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 77483. -/
theorem cell13_meet : iter 65 13883961106 = iter 65 124955649953 := by
  decide +kernel
/-- Cell 14 at j = 1471: u = 11427 + 1471*32768 = 48213155, B = 27770777362, arrivals 157/214. -/
theorem cell14_arrivals :
    iter 157 27770777362 = 1 ∧ iter 214 249936996257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27770777362 ↔ P 249936996257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27770777362 ≠ iter k 249936996257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1471: u = 27811 + 1471*131072 = 192834723, B = 111072800530, arrivals 75/205. -/
theorem cell16_arrivals :
    iter 75 111072800530 = 1 ∧ iter 205 999655204769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111072800530 ↔ P 999655204769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 204, value 2. -/
theorem cell16_meet : iter 204 111072800530 = iter 204 999655204769 := by
  decide +kernel
/-- Cell 17 at j = 1471: u = 224419 + 1471*262144 = 385838243, B = 222242828050, arrivals 122/171. -/
theorem cell17_arrivals :
    iter 122 222242828050 = 1 ∧ iter 171 2000185452449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222242828050 ↔ P 2000185452449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 222242828050 ≠ iter k 2000185452449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1471: u = 93347 + 1471*524288 = 771320995, B = 444280893202, arrivals 207/207. -/
theorem cell18_arrivals :
    iter 207 444280893202 = 1 ∧ iter 207 3998528038817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444280893202 ↔ P 3998528038817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 24765977. -/
theorem cell18_meet : iter 49 444280893202 = iter 49 3998528038817 := by
  decide +kernel
/-- Cell 28 at j = 1471: u = 409824419 + 1471*452984832 = 666750512291, B = 384048295079698, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 384048295079698 = 1 ∧ iter 242 3456434655717281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384048295079698 ↔ P 3456434655717281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 152237317313. -/
theorem cell28_meet : iter 43 384048295079698 = iter 43 3456434655717281 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1471: [0, 1, 2, 3, 6, 8, 9, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1694674 ≠ iter k 15252065 ∧
    iter k 3389842 ≠ iter k 30508577 ∧
    iter k 6782482 ≠ iter k 61042337 ∧
    iter k 13563154 ≠ iter k 122068385 ∧
    iter k 108510994 ≠ iter k 976598945 ∧
    iter k 434056978 ≠ iter k 3906512801 ∧
    iter k 868019986 ≠ iter k 7812179873 ∧
    iter k 1735356178 ≠ iter k 15618205601 ∧
    iter k 3471208210 ≠ iter k 31240873889 ∧
    iter k 27770777362 ≠ iter k 249936996257 ∧
    iter k 222242828050 ≠ iter k 2000185452449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1471
