set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1036.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1036, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1036 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1036.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1036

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










/-- Cell 0 at j = 1036: u = 0 + 1036*2 = 2072, B = 1193554, arrivals 125/133. -/
theorem cell0_arrivals :
    iter 125 1193554 = 1 ∧ iter 133 10741985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193554 ↔ P 10741985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 1193554 = iter 132 10741985 := by
  decide +kernel
/-- Cell 1 at j = 1036: u = 1 + 1036*4 = 4145, B = 2387602, arrivals 134/69. -/
theorem cell1_arrivals :
    iter 134 2387602 = 1 ∧ iter 69 21488417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2387602 ↔ P 21488417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2387602 ≠ iter k 21488417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1036: u = 7 + 1036*8 = 8295, B = 4778002, arrivals 127/173. -/
theorem cell2_arrivals :
    iter 127 4778002 = 1 ∧ iter 173 43002017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4778002 ↔ P 43002017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 4778002 = iter 172 43002017 := by
  decide +kernel
/-- Cell 3 at j = 1036: u = 11 + 1036*16 = 16587, B = 9554194, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 9554194 = 1 ∧ iter 166 85987745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9554194 ↔ P 85987745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 2760941. -/
theorem cell3_meet : iter 43 9554194 = iter 43 85987745 := by
  decide +kernel
/-- Cell 4 at j = 1036: u = 19 + 1036*32 = 33171, B = 19106578, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 19106578 = 1 ∧ iter 137 171959201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19106578 ↔ P 171959201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 230060. -/
theorem cell4_meet : iter 46 19106578 = iter 46 171959201 := by
  decide +kernel
/-- Cell 5 at j = 1036: u = 3 + 1036*64 = 66307, B = 38192914, arrivals 111/100. -/
theorem cell5_arrivals :
    iter 111 38192914 = 1 ∧ iter 100 343736225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38192914 ↔ P 343736225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38192914 ≠ iter k 343736225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1036: u = 99 + 1036*128 = 132707, B = 76439314, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 76439314 = 1 ∧ iter 139 687953825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76439314 ↔ P 687953825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 4304567. -/
theorem cell6_meet : iter 20 76439314 = iter 20 687953825 := by
  decide +kernel
/-- Cell 7 at j = 1036: u = 35 + 1036*256 = 265251, B = 152784658, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 152784658 = 1 ∧ iter 151 1375061921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152784658 ↔ P 1375061921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15295718. -/
theorem cell7_meet : iter 16 152784658 = iter 16 1375061921 := by
  decide +kernel
/-- Cell 8 at j = 1036: u = 419 + 1036*512 = 530851, B = 305770258, arrivals 171/103. -/
theorem cell8_arrivals :
    iter 171 305770258 = 1 ∧ iter 103 2751932321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305770258 ↔ P 2751932321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 305770258 = iter 170 2751932321 := by
  decide +kernel
/-- Cell 9 at j = 1036: u = 675 + 1036*1024 = 1061539, B = 611446546, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 611446546 = 1 ∧ iter 142 5503018913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611446546 ↔ P 5503018913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 107, value 1973. -/
theorem cell9_meet : iter 107 611446546 = iter 107 5503018913 := by
  decide +kernel
/-- Cell 10 at j = 1036: u = 163 + 1036*2048 = 2121891, B = 1222209298, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 1222209298 = 1 ∧ iter 108 10999883681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222209298 ↔ P 10999883681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 103592. -/
theorem cell10_meet : iter 69 1222209298 = iter 69 10999883681 := by
  decide +kernel
/-- Cell 11 at j = 1036: u = 1187 + 1036*4096 = 4244643, B = 2444914450, arrivals 144/201. -/
theorem cell11_arrivals :
    iter 144 2444914450 = 1 ∧ iter 201 22004230049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2444914450 ↔ P 22004230049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2444914450 ≠ iter k 22004230049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1036: u = 7331 + 1036*8192 = 8494243, B = 4892684050, arrivals 107/248. -/
theorem cell12_arrivals :
    iter 107 4892684050 = 1 ∧ iter 248 44034156449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4892684050 ↔ P 44034156449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4892684050 ≠ iter k 44034156449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1036: u = 3235 + 1036*16384 = 16977059, B = 9778786066, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 9778786066 = 1 ∧ iter 146 88009074593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9778786066 ↔ P 88009074593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 46046. -/
theorem cell13_meet : iter 70 9778786066 = iter 70 88009074593 := by
  decide +kernel
/-- Cell 14 at j = 1036: u = 11427 + 1036*32768 = 33959075, B = 19560427282, arrivals 158/288. -/
theorem cell14_arrivals :
    iter 158 19560427282 = 1 ∧ iter 288 176043845537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19560427282 ↔ P 176043845537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 287, value 2. -/
theorem cell14_meet : iter 287 19560427282 = iter 287 176043845537 := by
  decide +kernel
/-- Cell 16 at j = 1036: u = 27811 + 1036*131072 = 135818403, B = 78231400210, arrivals 252/252. -/
theorem cell16_arrivals :
    iter 252 78231400210 = 1 ∧ iter 252 704082601889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78231400210 ↔ P 704082601889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 132463190. -/
theorem cell16_meet : iter 52 78231400210 = iter 52 704082601889 := by
  decide +kernel
/-- Cell 17 at j = 1036: u = 224419 + 1036*262144 = 271805603, B = 156560027410, arrivals 112/180. -/
theorem cell17_arrivals :
    iter 112 156560027410 = 1 ∧ iter 180 1409040246689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156560027410 ↔ P 1409040246689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 156560027410 = iter 179 1409040246689 := by
  decide +kernel
/-- Cell 18 at j = 1036: u = 93347 + 1036*524288 = 543255715, B = 312915291922, arrivals 227/273. -/
theorem cell18_arrivals :
    iter 227 312915291922 = 1 ∧ iter 273 2816237627297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312915291922 ↔ P 2816237627297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 312915291922 = iter 272 2816237627297 := by
  decide +kernel
/-- Cell 28 at j = 1036: u = 409824419 + 1036*452984832 = 469702110371, B = 270548415573778, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 270548415573778 = 1 ∧ iter 186 2434935740164001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270548415573778 ↔ P 2434935740164001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 13405724462. -/
theorem cell28_meet : iter 46 270548415573778 = iter 46 2434935740164001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1036: [1, 5, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2387602 ≠ iter k 21488417 ∧
    iter k 38192914 ≠ iter k 343736225 ∧
    iter k 2444914450 ≠ iter k 22004230049 ∧
    iter k 4892684050 ≠ iter k 44034156449 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1036
