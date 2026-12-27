set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 372.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 372, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 372 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 372.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ372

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










/-- Cell 0 at j = 372: u = 0 + 372*2 = 744, B = 428626, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 428626 = 1 ∧ iter 141 3857633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428626 ↔ P 3857633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 47. -/
theorem cell0_meet : iter 75 428626 = iter 75 3857633 := by
  decide +kernel
/-- Cell 1 at j = 372: u = 1 + 372*4 = 1489, B = 857746, arrivals 69/85. -/
theorem cell1_arrivals :
    iter 69 857746 = 1 ∧ iter 85 7719713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857746 ↔ P 7719713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 857746 = iter 84 7719713 := by
  decide +kernel
/-- Cell 2 at j = 372: u = 7 + 372*8 = 2983, B = 1718290, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 1718290 = 1 ∧ iter 143 15464609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1718290 ↔ P 15464609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 389. -/
theorem cell2_meet : iter 66 1718290 = iter 66 15464609 := by
  decide +kernel
/-- Cell 3 at j = 372: u = 11 + 372*16 = 5963, B = 3434770, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 3434770 = 1 ∧ iter 163 30912929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3434770 ↔ P 30912929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 314057. -/
theorem cell3_meet : iter 51 3434770 = iter 51 30912929 := by
  decide +kernel
/-- Cell 4 at j = 372: u = 19 + 372*32 = 11923, B = 6867730, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 6867730 = 1 ∧ iter 145 61809569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6867730 ↔ P 61809569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 4907. -/
theorem cell4_meet : iter 58 6867730 = iter 58 61809569 := by
  decide +kernel
/-- Cell 5 at j = 372: u = 3 + 372*64 = 23811, B = 13715218, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 13715218 = 1 ∧ iter 127 123436961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13715218 ↔ P 123436961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 274925. -/
theorem cell5_meet : iter 31 13715218 = iter 31 123436961 := by
  decide +kernel
/-- Cell 6 at j = 372: u = 99 + 372*128 = 47715, B = 27483922, arrivals 90/147. -/
theorem cell6_arrivals :
    iter 90 27483922 = 1 ∧ iter 147 247355297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27483922 ↔ P 247355297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 27483922 ≠ iter k 247355297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 372: u = 35 + 372*256 = 95267, B = 54873874, arrivals 59/59. -/
theorem cell7_arrivals :
    iter 59 54873874 = 1 ∧ iter 59 493864865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54873874 ↔ P 493864865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5493584. -/
theorem cell7_meet : iter 16 54873874 = iter 16 493864865 := by
  decide +kernel
/-- Cell 8 at j = 372: u = 419 + 372*512 = 190883, B = 109948690, arrivals 271/60. -/
theorem cell8_arrivals :
    iter 271 109948690 = 1 ∧ iter 60 989538209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109948690 ↔ P 989538209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 109948690 ≠ iter k 989538209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 372: u = 675 + 372*1024 = 381603, B = 219803410, arrivals 131/161. -/
theorem cell9_arrivals :
    iter 131 219803410 = 1 ∧ iter 161 1978230689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219803410 ↔ P 1978230689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 219803410 = iter 160 1978230689 := by
  decide +kernel
/-- Cell 10 at j = 372: u = 163 + 372*2048 = 762019, B = 438923026, arrivals 235/132. -/
theorem cell10_arrivals :
    iter 235 438923026 = 1 ∧ iter 132 3950307233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438923026 ↔ P 3950307233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 438923026 ≠ iter k 3950307233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 372: u = 1187 + 372*4096 = 1524899, B = 878341906, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 878341906 = 1 ∧ iter 117 7905077153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878341906 ↔ P 7905077153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 9274223. -/
theorem cell11_meet : iter 24 878341906 = iter 24 7905077153 := by
  decide +kernel
/-- Cell 12 at j = 372: u = 7331 + 372*8192 = 3054755, B = 1759538962, arrivals 153/164. -/
theorem cell12_arrivals :
    iter 153 1759538962 = 1 ∧ iter 164 15835850657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1759538962 ↔ P 15835850657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1759538962 ≠ iter k 15835850657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 372: u = 3235 + 372*16384 = 6098083, B = 3512495890, arrivals 162/119. -/
theorem cell13_arrivals :
    iter 162 3512495890 = 1 ∧ iter 119 31612463009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3512495890 ↔ P 31612463009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3512495890 ≠ iter k 31612463009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 372: u = 11427 + 372*32768 = 12201123, B = 7027846930, arrivals 136/166. -/
theorem cell14_arrivals :
    iter 136 7027846930 = 1 ∧ iter 166 63250622369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7027846930 ↔ P 63250622369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 7027846930 = iter 165 63250622369 := by
  decide +kernel
/-- Cell 16 at j = 372: u = 27811 + 372*131072 = 48786595, B = 28101078802, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 28101078802 = 1 ∧ iter 203 252909709217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28101078802 ↔ P 252909709217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 70411439. -/
theorem cell16_meet : iter 34 28101078802 = iter 34 252909709217 := by
  decide +kernel
/-- Cell 17 at j = 372: u = 224419 + 372*262144 = 97741987, B = 56299384594, arrivals 93/139. -/
theorem cell17_arrivals :
    iter 93 56299384594 = 1 ∧ iter 139 506694461345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56299384594 ↔ P 506694461345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 56299384594 = iter 138 506694461345 := by
  decide +kernel
/-- Cell 18 at j = 372: u = 93347 + 372*524288 = 195128483, B = 112394006290, arrivals 167/186. -/
theorem cell18_arrivals :
    iter 167 112394006290 = 1 ∧ iter 186 1011546056609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112394006290 ↔ P 1011546056609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 112394006290 ≠ iter k 1011546056609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 372: u = 409824419 + 372*452984832 = 168920181923, B = 97298024787730, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 97298024787730 = 1 ∧ iter 221 875682223089569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97298024787730 ↔ P 875682223089569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 38569082231. -/
theorem cell28_meet : iter 43 97298024787730 = iter 43 875682223089569 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 372: [6, 8, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27483922 ≠ iter k 247355297 ∧
    iter k 109948690 ≠ iter k 989538209 ∧
    iter k 438923026 ≠ iter k 3950307233 ∧
    iter k 1759538962 ≠ iter k 15835850657 ∧
    iter k 3512495890 ≠ iter k 31612463009 ∧
    iter k 112394006290 ≠ iter k 1011546056609 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ372
