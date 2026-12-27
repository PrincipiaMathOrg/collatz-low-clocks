set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 517.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 517, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 517 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 517.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ517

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










/-- Cell 0 at j = 517: u = 0 + 517*2 = 1034, B = 595666, arrivals 124/97. -/
theorem cell0_arrivals :
    iter 124 595666 = 1 ∧ iter 97 5360993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595666 ↔ P 5360993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 595666 ≠ iter k 5360993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 517: u = 1 + 517*4 = 2069, B = 1191826, arrivals 95/82. -/
theorem cell1_arrivals :
    iter 95 1191826 = 1 ∧ iter 82 10726433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191826 ↔ P 10726433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1191826 ≠ iter k 10726433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 517: u = 7 + 517*8 = 4143, B = 2386450, arrivals 69/210. -/
theorem cell2_arrivals :
    iter 69 2386450 = 1 ∧ iter 210 21478049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2386450 ↔ P 21478049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2386450 ≠ iter k 21478049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 517: u = 11 + 517*16 = 8283, B = 4771090, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 4771090 = 1 ∧ iter 100 42939809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4771090 ↔ P 42939809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 57449. -/
theorem cell3_meet : iter 46 4771090 = iter 46 42939809 := by
  decide +kernel
/-- Cell 4 at j = 517: u = 19 + 517*32 = 16563, B = 9540370, arrivals 174/128. -/
theorem cell4_arrivals :
    iter 174 9540370 = 1 ∧ iter 128 85863329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9540370 ↔ P 85863329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 173, value 2. -/
theorem cell4_meet : iter 173 9540370 = iter 173 85863329 := by
  decide +kernel
/-- Cell 5 at j = 517: u = 3 + 517*64 = 33091, B = 19060498, arrivals 118/175. -/
theorem cell5_arrivals :
    iter 118 19060498 = 1 ∧ iter 175 171544481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19060498 ↔ P 171544481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19060498 ≠ iter k 171544481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 517: u = 99 + 517*128 = 66275, B = 38174482, arrivals 73/214. -/
theorem cell6_arrivals :
    iter 73 38174482 = 1 ∧ iter 214 343570337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38174482 ↔ P 343570337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 38174482 ≠ iter k 343570337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 517: u = 35 + 517*256 = 132387, B = 76254994, arrivals 150/101. -/
theorem cell7_arrivals :
    iter 150 76254994 = 1 ∧ iter 101 686294945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76254994 ↔ P 686294945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 76254994 ≠ iter k 686294945 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 517: u = 419 + 517*512 = 265123, B = 152710930, arrivals 132/197. -/
theorem cell8_arrivals :
    iter 132 152710930 = 1 ∧ iter 197 1374398369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152710930 ↔ P 1374398369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 152710930 ≠ iter k 1374398369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 517: u = 675 + 517*1024 = 530083, B = 305327890, arrivals 76/125. -/
theorem cell9_arrivals :
    iter 76 305327890 = 1 ∧ iter 125 2747951009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305327890 ↔ P 2747951009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 305327890 ≠ iter k 2747951009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 517: u = 163 + 517*2048 = 1058979, B = 609971986, arrivals 107/264. -/
theorem cell10_arrivals :
    iter 107 609971986 = 1 ∧ iter 264 5489747873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609971986 ↔ P 5489747873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 609971986 ≠ iter k 5489747873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 517: u = 1187 + 517*4096 = 2118819, B = 1220439826, arrivals 108/92. -/
theorem cell11_arrivals :
    iter 108 1220439826 = 1 ∧ iter 92 10983958433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220439826 ↔ P 10983958433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 2. -/
theorem cell11_meet : iter 107 1220439826 = iter 107 10983958433 := by
  decide +kernel
/-- Cell 12 at j = 517: u = 7331 + 517*8192 = 4242595, B = 2443734802, arrivals 144/182. -/
theorem cell12_arrivals :
    iter 144 2443734802 = 1 ∧ iter 182 21993613217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2443734802 ↔ P 21993613217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 2443734802 = iter 181 21993613217 := by
  decide +kernel
/-- Cell 13 at j = 517: u = 3235 + 517*16384 = 8473763, B = 4880887570, arrivals 110/164. -/
theorem cell13_arrivals :
    iter 110 4880887570 = 1 ∧ iter 164 43927988129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4880887570 ↔ P 43927988129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 4880887570 = iter 163 43927988129 := by
  decide +kernel
/-- Cell 14 at j = 517: u = 11427 + 517*32768 = 16952483, B = 9764630290, arrivals 95/119. -/
theorem cell14_arrivals :
    iter 95 9764630290 = 1 ∧ iter 119 87881672609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9764630290 ↔ P 87881672609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 2. -/
theorem cell14_meet : iter 118 9764630290 = iter 118 87881672609 := by
  decide +kernel
/-- Cell 16 at j = 517: u = 27811 + 517*131072 = 67792035, B = 39048212242, arrivals 113/186. -/
theorem cell16_arrivals :
    iter 113 39048212242 = 1 ∧ iter 186 351433910177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39048212242 ↔ P 351433910177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39048212242 ≠ iter k 351433910177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 517: u = 224419 + 517*262144 = 135752867, B = 78193651474, arrivals 98/160. -/
theorem cell17_arrivals :
    iter 98 78193651474 = 1 ∧ iter 160 703742863265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78193651474 ↔ P 703742863265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 78193651474 = iter 159 703742863265 := by
  decide +kernel
/-- Cell 18 at j = 517: u = 93347 + 517*524288 = 271150243, B = 156182540050, arrivals 169/161. -/
theorem cell18_arrivals :
    iter 169 156182540050 = 1 ∧ iter 161 1405642860449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156182540050 ↔ P 1405642860449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 2. -/
theorem cell18_meet : iter 168 156182540050 = iter 168 1405642860449 := by
  decide +kernel
/-- Cell 28 at j = 517: u = 409824419 + 517*452984832 = 234602982563, B = 135131317956370, arrivals 193/323. -/
theorem cell28_arrivals :
    iter 193 135131317956370 = 1 ∧ iter 323 1216181861607329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135131317956370 ↔ P 1216181861607329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 322, value 2. -/
theorem cell28_meet : iter 322 135131317956370 = iter 322 1216181861607329 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 517: [0, 1, 2, 5, 6, 7, 8, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 595666 ≠ iter k 5360993 ∧
    iter k 1191826 ≠ iter k 10726433 ∧
    iter k 2386450 ≠ iter k 21478049 ∧
    iter k 19060498 ≠ iter k 171544481 ∧
    iter k 38174482 ≠ iter k 343570337 ∧
    iter k 76254994 ≠ iter k 686294945 ∧
    iter k 152710930 ≠ iter k 1374398369 ∧
    iter k 305327890 ≠ iter k 2747951009 ∧
    iter k 609971986 ≠ iter k 5489747873 ∧
    iter k 39048212242 ≠ iter k 351433910177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ517
