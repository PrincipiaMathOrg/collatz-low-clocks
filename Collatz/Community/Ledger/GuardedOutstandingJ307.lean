set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 307.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 307, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 307 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 307.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ307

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










/-- Cell 0 at j = 307: u = 0 + 307*2 = 614, B = 353746, arrivals 136/71. -/
theorem cell0_arrivals :
    iter 136 353746 = 1 ∧ iter 71 3183713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353746 ↔ P 3183713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 353746 ≠ iter k 3183713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 307: u = 1 + 307*4 = 1229, B = 707986, arrivals 110/99. -/
theorem cell1_arrivals :
    iter 110 707986 = 1 ∧ iter 99 6371873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707986 ↔ P 6371873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 707986 ≠ iter k 6371873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 307: u = 7 + 307*8 = 2463, B = 1418770, arrivals 157/103. -/
theorem cell2_arrivals :
    iter 157 1418770 = 1 ∧ iter 103 12768929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1418770 ↔ P 12768929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 1418770 = iter 156 12768929 := by
  decide +kernel
/-- Cell 3 at j = 307: u = 11 + 307*16 = 4923, B = 2835730, arrivals 93/177. -/
theorem cell3_arrivals :
    iter 93 2835730 = 1 ∧ iter 177 25521569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2835730 ↔ P 25521569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 2835730 = iter 176 25521569 := by
  decide +kernel
/-- Cell 4 at j = 307: u = 19 + 307*32 = 9843, B = 5669650, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 5669650 = 1 ∧ iter 94 51026849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5669650 ↔ P 51026849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 127856. -/
theorem cell4_meet : iter 34 5669650 = iter 34 51026849 := by
  decide +kernel
/-- Cell 5 at j = 307: u = 3 + 307*64 = 19651, B = 11319058, arrivals 79/125. -/
theorem cell5_arrivals :
    iter 79 11319058 = 1 ∧ iter 125 101871521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11319058 ↔ P 101871521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 11319058 = iter 124 101871521 := by
  decide +kernel
/-- Cell 6 at j = 307: u = 99 + 307*128 = 39395, B = 22691602, arrivals 107/77. -/
theorem cell6_arrivals :
    iter 107 22691602 = 1 ∧ iter 77 204224417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22691602 ↔ P 204224417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 22691602 = iter 106 204224417 := by
  decide +kernel
/-- Cell 7 at j = 307: u = 35 + 307*256 = 78627, B = 45289234, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 45289234 = 1 ∧ iter 143 407603105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45289234 ↔ P 407603105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 15302378. -/
theorem cell7_meet : iter 19 45289234 = iter 19 407603105 := by
  decide +kernel
/-- Cell 8 at j = 307: u = 419 + 307*512 = 157603, B = 90779410, arrivals 163/98. -/
theorem cell8_arrivals :
    iter 163 90779410 = 1 ∧ iter 98 817014689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90779410 ↔ P 817014689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 90779410 ≠ iter k 817014689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 307: u = 675 + 307*1024 = 315043, B = 181464850, arrivals 99/107. -/
theorem cell9_arrivals :
    iter 99 181464850 = 1 ∧ iter 107 1633183649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181464850 ↔ P 1633183649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 2. -/
theorem cell9_meet : iter 106 181464850 = iter 106 1633183649 := by
  decide +kernel
/-- Cell 10 at j = 307: u = 163 + 307*2048 = 628899, B = 362245906, arrivals 81/81. -/
theorem cell10_arrivals :
    iter 81 362245906 = 1 ∧ iter 81 3260213153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362245906 ↔ P 3260213153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 33, value 605108. -/
theorem cell10_meet : iter 33 362245906 = iter 33 3260213153 := by
  decide +kernel
/-- Cell 11 at j = 307: u = 1187 + 307*4096 = 1258659, B = 724987666, arrivals 112/166. -/
theorem cell11_arrivals :
    iter 112 724987666 = 1 ∧ iter 166 6524888993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724987666 ↔ P 6524888993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 724987666 = iter 165 6524888993 := by
  decide +kernel
/-- Cell 12 at j = 307: u = 7331 + 307*8192 = 2522275, B = 1452830482, arrivals 167/186. -/
theorem cell12_arrivals :
    iter 167 1452830482 = 1 ∧ iter 186 13075474337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1452830482 ↔ P 13075474337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1452830482 ≠ iter k 13075474337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 307: u = 3235 + 307*16384 = 5033123, B = 2899078930, arrivals 168/149. -/
theorem cell13_arrivals :
    iter 168 2899078930 = 1 ∧ iter 149 26091710369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2899078930 ↔ P 26091710369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2899078930 ≠ iter k 26091710369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 307: u = 11427 + 307*32768 = 10071203, B = 5801013010, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 5801013010 = 1 ∧ iter 142 52209117089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5801013010 ↔ P 52209117089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 145682. -/
theorem cell14_meet : iter 66 5801013010 = iter 66 52209117089 := by
  decide +kernel
/-- Cell 16 at j = 307: u = 27811 + 307*131072 = 40266915, B = 23193743122, arrivals 236/236. -/
theorem cell16_arrivals :
    iter 236 23193743122 = 1 ∧ iter 236 208743688097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23193743122 ↔ P 208743688097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 232461515. -/
theorem cell16_meet : iter 32 23193743122 = iter 32 208743688097 := by
  decide +kernel
/-- Cell 17 at j = 307: u = 224419 + 307*262144 = 80702627, B = 46484713234, arrivals 191/172. -/
theorem cell17_arrivals :
    iter 191 46484713234 = 1 ∧ iter 172 418362419105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46484713234 ↔ P 418362419105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 46484713234 ≠ iter k 418362419105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 307: u = 93347 + 307*524288 = 161049763, B = 92764663570, arrivals 92/165. -/
theorem cell18_arrivals :
    iter 92 92764663570 = 1 ∧ iter 165 834881972129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92764663570 ↔ P 834881972129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 92764663570 ≠ iter k 834881972129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 307: u = 409824419 + 307*452984832 = 139476167843, B = 80338272677650, arrivals 197/124. -/
theorem cell28_arrivals :
    iter 197 80338272677650 = 1 ∧ iter 124 723044454098849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80338272677650 ↔ P 723044454098849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 80338272677650 ≠ iter k 723044454098849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 307: [0, 1, 8, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 353746 ≠ iter k 3183713 ∧
    iter k 707986 ≠ iter k 6371873 ∧
    iter k 90779410 ≠ iter k 817014689 ∧
    iter k 1452830482 ≠ iter k 13075474337 ∧
    iter k 2899078930 ≠ iter k 26091710369 ∧
    iter k 46484713234 ≠ iter k 418362419105 ∧
    iter k 92764663570 ≠ iter k 834881972129 ∧
    iter k 80338272677650 ≠ iter k 723044454098849 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ307
