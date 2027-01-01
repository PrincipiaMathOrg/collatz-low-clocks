set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1740.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1740, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1740 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1740.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1740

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










/-- Cell 0 at j = 1740: u = 0 + 1740*2 = 3480, B = 2004562, arrivals 94/148. -/
theorem cell0_arrivals :
    iter 94 2004562 = 1 ∧ iter 148 18041057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2004562 ↔ P 18041057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2004562 = iter 147 18041057 := by
  decide +kernel
/-- Cell 1 at j = 1740: u = 1 + 1740*4 = 6961, B = 4009618, arrivals 65/79. -/
theorem cell1_arrivals :
    iter 65 4009618 = 1 ∧ iter 79 36086561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4009618 ↔ P 36086561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 4009618 = iter 78 36086561 := by
  decide +kernel
/-- Cell 2 at j = 1740: u = 7 + 1740*8 = 13927, B = 8022034, arrivals 96/180. -/
theorem cell2_arrivals :
    iter 96 8022034 = 1 ∧ iter 180 72198305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8022034 ↔ P 72198305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 179, value 2. -/
theorem cell2_meet : iter 179 8022034 = iter 179 72198305 := by
  decide +kernel
/-- Cell 3 at j = 1740: u = 11 + 1740*16 = 27851, B = 16042258, arrivals 97/178. -/
theorem cell3_arrivals :
    iter 97 16042258 = 1 ∧ iter 178 144380321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16042258 ↔ P 144380321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16042258 ≠ iter k 144380321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1740: u = 19 + 1740*32 = 55699, B = 32082706, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 32082706 = 1 ∧ iter 98 288744353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32082706 ↔ P 288744353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 190550. -/
theorem cell4_meet : iter 28 32082706 = iter 28 288744353 := by
  decide +kernel
/-- Cell 5 at j = 1740: u = 3 + 1740*64 = 111363, B = 64145170, arrivals 115/99. -/
theorem cell5_arrivals :
    iter 115 64145170 = 1 ∧ iter 99 577306529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64145170 ↔ P 577306529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 114, value 2. -/
theorem cell5_meet : iter 114 64145170 = iter 114 577306529 := by
  decide +kernel
/-- Cell 6 at j = 1740: u = 99 + 1740*128 = 222819, B = 128343826, arrivals 84/127. -/
theorem cell6_arrivals :
    iter 84 128343826 = 1 ∧ iter 127 1155094433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128343826 ↔ P 1155094433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 128343826 ≠ iter k 1155094433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1740: u = 35 + 1740*256 = 445475, B = 256593682, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 256593682 = 1 ∧ iter 174 2309343137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256593682 ↔ P 2309343137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25688342. -/
theorem cell7_meet : iter 16 256593682 = iter 16 2309343137 := by
  decide +kernel
/-- Cell 8 at j = 1740: u = 419 + 1740*512 = 891299, B = 513388306, arrivals 183/102. -/
theorem cell8_arrivals :
    iter 183 513388306 = 1 ∧ iter 102 4620494753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513388306 ↔ P 4620494753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 513388306 ≠ iter k 4620494753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1740: u = 675 + 1740*1024 = 1782435, B = 1026682642, arrivals 87/87. -/
theorem cell9_arrivals :
    iter 87 1026682642 = 1 ∧ iter 87 9240143777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026682642 ↔ P 9240143777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 80, value 128. -/
theorem cell9_meet : iter 80 1026682642 = iter 80 9240143777 := by
  decide +kernel
/-- Cell 10 at j = 1740: u = 163 + 1740*2048 = 3563683, B = 2052681490, arrivals 104/215. -/
theorem cell10_arrivals :
    iter 104 2052681490 = 1 ∧ iter 215 18474133409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2052681490 ↔ P 18474133409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2052681490 ≠ iter k 18474133409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1740: u = 1187 + 1740*4096 = 7128227, B = 4105858834, arrivals 89/262. -/
theorem cell11_arrivals :
    iter 89 4105858834 = 1 ∧ iter 262 36952729505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4105858834 ↔ P 36952729505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4105858834 ≠ iter k 36952729505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1740: u = 7331 + 1740*8192 = 14261411, B = 8214572818, arrivals 106/125. -/
theorem cell12_arrivals :
    iter 106 8214572818 = 1 ∧ iter 125 73931155361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8214572818 ↔ P 73931155361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8214572818 ≠ iter k 73931155361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1740: u = 3235 + 1740*16384 = 28511395, B = 16422563602, arrivals 245/188. -/
theorem cell13_arrivals :
    iter 245 16422563602 = 1 ∧ iter 188 147803072417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16422563602 ↔ P 147803072417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16422563602 ≠ iter k 147803072417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1740: u = 11427 + 1740*32768 = 57027747, B = 32847982354, arrivals 162/246. -/
theorem cell14_arrivals :
    iter 162 32847982354 = 1 ∧ iter 246 295631841185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32847982354 ↔ P 295631841185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 245, value 2. -/
theorem cell14_meet : iter 245 32847982354 = iter 245 295631841185 := by
  decide +kernel
/-- Cell 16 at j = 1740: u = 27811 + 1740*131072 = 228093091, B = 131381620498, arrivals 191/94. -/
theorem cell16_arrivals :
    iter 191 131381620498 = 1 ∧ iter 94 1182434584481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131381620498 ↔ P 1182434584481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 131381620498 ≠ iter k 1182434584481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1740: u = 224419 + 1740*262144 = 456354979, B = 262860467986, arrivals 95/222. -/
theorem cell17_arrivals :
    iter 95 262860467986 = 1 ∧ iter 222 2365744211873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262860467986 ↔ P 2365744211873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 262860467986 ≠ iter k 2365744211873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1740: u = 93347 + 1740*524288 = 912354467, B = 525516173074, arrivals 185/185. -/
theorem cell18_arrivals :
    iter 185 525516173074 = 1 ∧ iter 185 4729645557665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525516173074 ↔ P 4729645557665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 555507722. -/
theorem cell18_meet : iter 40 525516173074 = iter 40 4729645557665 := by
  decide +kernel
/-- Cell 28 at j = 1740: u = 409824419 + 1740*452984832 = 788603432099, B = 454235576889106, arrivals 190/136. -/
theorem cell28_arrivals :
    iter 190 454235576889106 = 1 ∧ iter 136 4088120192001953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454235576889106 ↔ P 4088120192001953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 189, value 2. -/
theorem cell28_meet : iter 189 454235576889106 = iter 189 4088120192001953 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1740: [3, 6, 8, 10, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16042258 ≠ iter k 144380321 ∧
    iter k 128343826 ≠ iter k 1155094433 ∧
    iter k 513388306 ≠ iter k 4620494753 ∧
    iter k 2052681490 ≠ iter k 18474133409 ∧
    iter k 4105858834 ≠ iter k 36952729505 ∧
    iter k 8214572818 ≠ iter k 73931155361 ∧
    iter k 16422563602 ≠ iter k 147803072417 ∧
    iter k 131381620498 ≠ iter k 1182434584481 ∧
    iter k 262860467986 ≠ iter k 2365744211873 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1740
