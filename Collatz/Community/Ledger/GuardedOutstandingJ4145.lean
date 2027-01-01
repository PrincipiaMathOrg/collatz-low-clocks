set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4145.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4145, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4145 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4145.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4145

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










/-- Cell 0 at j = 4145: u = 0 + 4145*2 = 8290, B = 4775122, arrivals 70/135. -/
theorem cell0_arrivals :
    iter 70 4775122 = 1 ∧ iter 135 42976097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4775122 ↔ P 42976097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4775122 ≠ iter k 42976097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4145: u = 1 + 4145*4 = 16581, B = 9550738, arrivals 239/174. -/
theorem cell1_arrivals :
    iter 239 9550738 = 1 ∧ iter 174 85956641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9550738 ↔ P 85956641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9550738 ≠ iter k 85956641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4145: u = 7 + 4145*8 = 33167, B = 19104274, arrivals 194/137. -/
theorem cell2_arrivals :
    iter 194 19104274 = 1 ∧ iter 137 171938465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19104274 ↔ P 171938465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19104274 ≠ iter k 171938465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4145: u = 11 + 4145*16 = 66331, B = 38206738, arrivals 73/214. -/
theorem cell3_arrivals :
    iter 73 38206738 = 1 ∧ iter 214 343860641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38206738 ↔ P 343860641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38206738 ≠ iter k 343860641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4145: u = 19 + 4145*32 = 132659, B = 76411666, arrivals 177/150. -/
theorem cell4_arrivals :
    iter 177 76411666 = 1 ∧ iter 150 687704993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76411666 ↔ P 687704993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76411666 ≠ iter k 687704993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4145: u = 3 + 4145*64 = 265283, B = 152803090, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 152803090 = 1 ∧ iter 140 1375227809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152803090 ↔ P 1375227809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 1635428. -/
theorem cell5_meet : iter 43 152803090 = iter 43 1375227809 := by
  decide +kernel
/-- Cell 6 at j = 4145: u = 99 + 4145*128 = 530659, B = 305659666, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 305659666 = 1 ∧ iter 141 2750936993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305659666 ↔ P 2750936993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 1316. -/
theorem cell6_meet : iter 105 305659666 = iter 105 2750936993 := by
  decide +kernel
/-- Cell 7 at j = 4145: u = 35 + 4145*256 = 1061155, B = 611225362, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 611225362 = 1 ∧ iter 153 5501028257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611225362 ↔ P 5501028257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 91787330. -/
theorem cell7_meet : iter 17 611225362 = iter 17 5501028257 := by
  decide +kernel
/-- Cell 8 at j = 4145: u = 419 + 4145*512 = 2122659, B = 1222651666, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 1222651666 = 1 ∧ iter 200 11003864993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222651666 ↔ P 11003864993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 103277720. -/
theorem cell8_meet : iter 21 1222651666 = iter 21 11003864993 := by
  decide +kernel
/-- Cell 9 at j = 4145: u = 675 + 4145*1024 = 4245155, B = 2445209362, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2445209362 = 1 ∧ iter 144 22006884257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2445209362 ↔ P 22006884257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 103273751. -/
theorem cell9_meet : iter 22 2445209362 = iter 22 22006884257 := by
  decide +kernel
/-- Cell 10 at j = 4145: u = 163 + 4145*2048 = 8489123, B = 4889734930, arrivals 145/202. -/
theorem cell10_arrivals :
    iter 145 4889734930 = 1 ∧ iter 202 44007614369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4889734930 ↔ P 44007614369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4889734930 ≠ iter k 44007614369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4145: u = 1187 + 4145*4096 = 16979107, B = 9779965714, arrivals 249/119. -/
theorem cell11_arrivals :
    iter 249 9779965714 = 1 ∧ iter 119 88019691425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9779965714 ↔ P 88019691425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 9779965714 = iter 248 88019691425 := by
  decide +kernel
/-- Cell 12 at j = 4145: u = 7331 + 4145*8192 = 33963171, B = 19562786578, arrivals 147/204. -/
theorem cell12_arrivals :
    iter 147 19562786578 = 1 ∧ iter 204 176065079201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19562786578 ↔ P 176065079201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19562786578 ≠ iter k 176065079201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4145: u = 3235 + 4145*16384 = 67914915, B = 39118991122, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 39118991122 = 1 ∧ iter 148 352070920097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39118991122 ↔ P 352070920097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 209. -/
theorem cell13_meet : iter 121 39118991122 = iter 121 352070920097 := by
  decide +kernel
/-- Cell 14 at j = 4145: u = 11427 + 4145*32768 = 135834787, B = 78240837394, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 78240837394 = 1 ∧ iter 133 704167536545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78240837394 ↔ P 704167536545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 74519534. -/
theorem cell14_meet : iter 56 78240837394 = iter 56 704167536545 := by
  decide +kernel
/-- Cell 16 at j = 4145: u = 27811 + 4145*131072 = 543321251, B = 312953040658, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 312953040658 = 1 ∧ iter 151 2816577365921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312953040658 ↔ P 2816577365921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 1316. -/
theorem cell16_meet : iter 115 312953040658 = iter 115 2816577365921 := by
  decide +kernel
/-- Cell 17 at j = 4145: u = 224419 + 4145*262144 = 1086811299, B = 626003308306, arrivals 190/274. -/
theorem cell17_arrivals :
    iter 190 626003308306 = 1 ∧ iter 274 5634029774753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626003308306 ↔ P 5634029774753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 626003308306 = iter 273 5634029774753 := by
  decide +kernel
/-- Cell 18 at j = 4145: u = 93347 + 4145*524288 = 2173267107, B = 1251801853714, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1251801853714 = 1 ∧ iter 153 11266216683425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251801853714 ↔ P 11266216683425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 14162465. -/
theorem cell18_meet : iter 83 1251801853714 = iter 83 11266216683425 := by
  decide +kernel
/-- Cell 28 at j = 4145: u = 409824419 + 4145*452984832 = 1878031953059, B = 1081746404962066, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1081746404962066 = 1 ∧ iter 177 9735717644658593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081746404962066 ↔ P 9735717644658593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 254107193654. -/
theorem cell28_meet : iter 39 1081746404962066 = iter 39 9735717644658593 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4145: [0, 1, 2, 3, 4, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4775122 ≠ iter k 42976097 ∧
    iter k 9550738 ≠ iter k 85956641 ∧
    iter k 19104274 ≠ iter k 171938465 ∧
    iter k 38206738 ≠ iter k 343860641 ∧
    iter k 76411666 ≠ iter k 687704993 ∧
    iter k 4889734930 ≠ iter k 44007614369 ∧
    iter k 19562786578 ≠ iter k 176065079201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ4145
