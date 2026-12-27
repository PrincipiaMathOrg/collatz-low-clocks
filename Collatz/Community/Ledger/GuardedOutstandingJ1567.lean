set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1567.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1567, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1567 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1567.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1567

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










/-- Cell 0 at j = 1567: u = 0 + 1567*2 = 3134, B = 1805266, arrivals 62/124. -/
theorem cell0_arrivals :
    iter 62 1805266 = 1 ∧ iter 124 16247393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1805266 ↔ P 16247393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1805266 = iter 123 16247393 := by
  decide +kernel
/-- Cell 1 at j = 1567: u = 1 + 1567*4 = 6269, B = 3611026, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 3611026 = 1 ∧ iter 79 32499233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3611026 ↔ P 32499233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 50, value 911. -/
theorem cell1_meet : iter 50 3611026 = iter 50 32499233 := by
  decide +kernel
/-- Cell 2 at j = 1567: u = 7 + 1567*8 = 12543, B = 7224850, arrivals 153/96. -/
theorem cell2_arrivals :
    iter 153 7224850 = 1 ∧ iter 96 65023649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7224850 ↔ P 65023649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7224850 ≠ iter k 65023649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1567: u = 11 + 1567*16 = 25083, B = 14447890, arrivals 97/65. -/
theorem cell3_arrivals :
    iter 97 14447890 = 1 ∧ iter 65 130031009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14447890 ↔ P 130031009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 14447890 = iter 96 130031009 := by
  decide +kernel
/-- Cell 4 at j = 1567: u = 19 + 1567*32 = 50163, B = 28893970, arrivals 155/174. -/
theorem cell4_arrivals :
    iter 155 28893970 = 1 ∧ iter 174 260045729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28893970 ↔ P 260045729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28893970 ≠ iter k 260045729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1567: u = 3 + 1567*64 = 100291, B = 57767698, arrivals 175/175. -/
theorem cell5_arrivals :
    iter 175 57767698 = 1 ∧ iter 175 519909281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57767698 ↔ P 519909281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 771977. -/
theorem cell5_meet : iter 30 57767698 = iter 30 519909281 := by
  decide +kernel
/-- Cell 6 at j = 1567: u = 99 + 1567*128 = 200675, B = 115588882, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 115588882 = 1 ∧ iter 138 1040299937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115588882 ↔ P 1040299937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 13763. -/
theorem cell6_meet : iter 59 115588882 = iter 59 1040299937 := by
  decide +kernel
/-- Cell 7 at j = 1567: u = 35 + 1567*256 = 401187, B = 231083794, arrivals 69/69. -/
theorem cell7_arrivals :
    iter 69 231083794 = 1 ∧ iter 69 2079754145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231083794 ↔ P 2079754145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 52052564. -/
theorem cell7_meet : iter 18 231083794 = iter 18 2079754145 := by
  decide +kernel
/-- Cell 8 at j = 1567: u = 419 + 1567*512 = 802723, B = 462368530, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 462368530 = 1 ∧ iter 140 4161316769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462368530 ↔ P 4161316769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 927875. -/
theorem cell8_meet : iter 47 462368530 = iter 47 4161316769 := by
  decide +kernel
/-- Cell 9 at j = 1567: u = 675 + 1567*1024 = 1605283, B = 924643090, arrivals 160/179. -/
theorem cell9_arrivals :
    iter 160 924643090 = 1 ∧ iter 179 8321787809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924643090 ↔ P 8321787809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 924643090 ≠ iter k 8321787809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1567: u = 163 + 1567*2048 = 3209379, B = 1848602386, arrivals 180/180. -/
theorem cell10_arrivals :
    iter 180 1848602386 = 1 ∧ iter 180 16637421473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1848602386 ↔ P 16637421473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 125. -/
theorem cell10_meet : iter 111 1848602386 = iter 111 16637421473 := by
  decide +kernel
/-- Cell 11 at j = 1567: u = 1187 + 1567*4096 = 6419619, B = 3697700626, arrivals 89/181. -/
theorem cell11_arrivals :
    iter 89 3697700626 = 1 ∧ iter 181 33279305633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3697700626 ↔ P 33279305633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3697700626 = iter 180 33279305633 := by
  decide +kernel
/-- Cell 12 at j = 1567: u = 7331 + 1567*8192 = 12844195, B = 7398256402, arrivals 106/171. -/
theorem cell12_arrivals :
    iter 106 7398256402 = 1 ∧ iter 171 66584307617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7398256402 ↔ P 66584307617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7398256402 ≠ iter k 66584307617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1567: u = 3235 + 1567*16384 = 25676963, B = 14789930770, arrivals 172/267. -/
theorem cell13_arrivals :
    iter 172 14789930770 = 1 ∧ iter 267 133109376929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14789930770 ↔ P 133109376929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14789930770 ≠ iter k 133109376929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1567: u = 11427 + 1567*32768 = 51358883, B = 29582716690, arrivals 192/184. -/
theorem cell14_arrivals :
    iter 192 29582716690 = 1 ∧ iter 184 266244450209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29582716690 ↔ P 266244450209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 29582716690 = iter 191 266244450209 := by
  decide +kernel
/-- Cell 16 at j = 1567: u = 27811 + 1567*131072 = 205417635, B = 118320557842, arrivals 110/186. -/
theorem cell16_arrivals :
    iter 110 118320557842 = 1 ∧ iter 186 1064885020577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118320557842 ↔ P 1064885020577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 118320557842 = iter 185 1064885020577 := by
  decide +kernel
/-- Cell 17 at j = 1567: u = 224419 + 1567*262144 = 411004067, B = 236738342674, arrivals 206/206. -/
theorem cell17_arrivals :
    iter 206 236738342674 = 1 ∧ iter 206 2130645084065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236738342674 ↔ P 2130645084065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 83, value 892793. -/
theorem cell17_meet : iter 83 236738342674 = iter 83 2130645084065 := by
  decide +kernel
/-- Cell 18 at j = 1567: u = 93347 + 1567*524288 = 821652643, B = 473271922450, arrivals 169/150. -/
theorem cell18_arrivals :
    iter 169 473271922450 = 1 ∧ iter 150 4259447302049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473271922450 ↔ P 4259447302049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 473271922450 ≠ iter k 4259447302049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1567: u = 409824419 + 1567*452984832 = 710237056163, B = 409096544349970, arrivals 185/277. -/
theorem cell28_arrivals :
    iter 185 409096544349970 = 1 ∧ iter 277 3681868899149729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409096544349970 ↔ P 3681868899149729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 409096544349970 = iter 276 3681868899149729 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1567: [2, 4, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7224850 ≠ iter k 65023649 ∧
    iter k 28893970 ≠ iter k 260045729 ∧
    iter k 924643090 ≠ iter k 8321787809 ∧
    iter k 7398256402 ≠ iter k 66584307617 ∧
    iter k 14789930770 ≠ iter k 133109376929 ∧
    iter k 473271922450 ≠ iter k 4259447302049 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1567
