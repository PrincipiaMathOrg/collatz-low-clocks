set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 214.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 214, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 214 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 214.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ214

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










/-- Cell 0 at j = 214: u = 0 + 214*2 = 428, B = 246610, arrivals 94/110. -/
theorem cell0_arrivals :
    iter 94 246610 = 1 ∧ iter 110 2219489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246610 ↔ P 2219489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 246610 = iter 109 2219489 := by
  decide +kernel
/-- Cell 1 at j = 214: u = 1 + 214*4 = 857, B = 493714, arrivals 54/54. -/
theorem cell1_arrivals :
    iter 54 493714 = 1 ∧ iter 54 4443425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493714 ↔ P 4443425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 250229. -/
theorem cell1_meet : iter 20 493714 = iter 20 4443425 := by
  decide +kernel
/-- Cell 2 at j = 214: u = 7 + 214*8 = 1719, B = 990226, arrivals 63/101. -/
theorem cell2_arrivals :
    iter 63 990226 = 1 ∧ iter 101 8912033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990226 ↔ P 8912033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 990226 = iter 100 8912033 := by
  decide +kernel
/-- Cell 3 at j = 214: u = 11 + 214*16 = 3435, B = 1978642, arrivals 67/140. -/
theorem cell3_arrivals :
    iter 67 1978642 = 1 ∧ iter 140 17807777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1978642 ↔ P 17807777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1978642 ≠ iter k 17807777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 214: u = 19 + 214*32 = 6867, B = 3955474, arrivals 84/187. -/
theorem cell4_arrivals :
    iter 84 3955474 = 1 ∧ iter 187 35599265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3955474 ↔ P 35599265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3955474 ≠ iter k 35599265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 214: u = 3 + 214*64 = 13699, B = 7890706, arrivals 96/123. -/
theorem cell5_arrivals :
    iter 96 7890706 = 1 ∧ iter 123 71016353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7890706 ↔ P 71016353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7890706 ≠ iter k 71016353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 214: u = 99 + 214*128 = 27491, B = 15834898, arrivals 70/170. -/
theorem cell6_arrivals :
    iter 70 15834898 = 1 ∧ iter 170 142514081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15834898 ↔ P 142514081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 15834898 = iter 169 142514081 := by
  decide +kernel
/-- Cell 7 at j = 214: u = 35 + 214*256 = 54819, B = 31575826, arrivals 190/98. -/
theorem cell7_arrivals :
    iter 190 31575826 = 1 ∧ iter 98 284182433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31575826 ↔ P 284182433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 189, value 2. -/
theorem cell7_meet : iter 189 31575826 = iter 189 284182433 := by
  decide +kernel
/-- Cell 8 at j = 214: u = 419 + 214*512 = 109987, B = 63352594, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 63352594 = 1 ∧ iter 115 570173345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63352594 ↔ P 570173345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 127136. -/
theorem cell8_meet : iter 47 63352594 = iter 47 570173345 := by
  decide +kernel
/-- Cell 9 at j = 214: u = 675 + 214*1024 = 219811, B = 126611218, arrivals 173/89. -/
theorem cell9_arrivals :
    iter 173 126611218 = 1 ∧ iter 89 1139500961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126611218 ↔ P 1139500961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 126611218 = iter 172 1139500961 := by
  decide +kernel
/-- Cell 10 at j = 214: u = 163 + 214*2048 = 438435, B = 252538642, arrivals 193/104. -/
theorem cell10_arrivals :
    iter 193 252538642 = 1 ∧ iter 104 2272847777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252538642 ↔ P 2272847777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 252538642 ≠ iter k 2272847777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 214: u = 1187 + 214*4096 = 877731, B = 505573138, arrivals 156/105. -/
theorem cell11_arrivals :
    iter 156 505573138 = 1 ∧ iter 105 4550158241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505573138 ↔ P 4550158241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 505573138 ≠ iter k 4550158241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 214: u = 7331 + 214*8192 = 1760419, B = 1014001426, arrivals 76/195. -/
theorem cell12_arrivals :
    iter 76 1014001426 = 1 ∧ iter 195 9126012833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014001426 ↔ P 9126012833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1014001426 ≠ iter k 9126012833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 214: u = 3235 + 214*16384 = 3509411, B = 2021420818, arrivals 123/169. -/
theorem cell13_arrivals :
    iter 123 2021420818 = 1 ∧ iter 169 18192787361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2021420818 ↔ P 18192787361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 2021420818 = iter 168 18192787361 := by
  decide +kernel
/-- Cell 14 at j = 214: u = 11427 + 214*32768 = 7023779, B = 4045696786, arrivals 124/197. -/
theorem cell14_arrivals :
    iter 124 4045696786 = 1 ∧ iter 197 36411271073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4045696786 ↔ P 36411271073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4045696786 ≠ iter k 36411271073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 214: u = 27811 + 214*131072 = 28077219, B = 16172478226, arrivals 237/237. -/
theorem cell16_arrivals :
    iter 237 16172478226 = 1 ∧ iter 237 145552304033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16172478226 ↔ P 145552304033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 77979125. -/
theorem cell16_meet : iter 60 16172478226 = iter 60 145552304033 := by
  decide +kernel
/-- Cell 17 at j = 214: u = 224419 + 214*262144 = 56323235, B = 32442183442, arrivals 97/208. -/
theorem cell17_arrivals :
    iter 97 32442183442 = 1 ∧ iter 208 291979650977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32442183442 ↔ P 291979650977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 32442183442 ≠ iter k 291979650977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 214: u = 93347 + 214*524288 = 112290979, B = 64679603986, arrivals 239/201. -/
theorem cell18_arrivals :
    iter 239 64679603986 = 1 ∧ iter 201 582116435873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64679603986 ↔ P 582116435873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 64679603986 = iter 238 582116435873 := by
  decide +kernel
/-- Cell 28 at j = 214: u = 409824419 + 214*452984832 = 97348578467, B = 56072781197074, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 56072781197074 = 1 ∧ iter 214 504655030773665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56072781197074 ↔ P 504655030773665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 172, value 1010. -/
theorem cell28_meet : iter 172 56072781197074 = iter 172 504655030773665 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 214: [3, 4, 5, 10, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1978642 ≠ iter k 17807777 ∧
    iter k 3955474 ≠ iter k 35599265 ∧
    iter k 7890706 ≠ iter k 71016353 ∧
    iter k 252538642 ≠ iter k 2272847777 ∧
    iter k 505573138 ≠ iter k 4550158241 ∧
    iter k 1014001426 ≠ iter k 9126012833 ∧
    iter k 4045696786 ≠ iter k 36411271073 ∧
    iter k 32442183442 ≠ iter k 291979650977 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ214
