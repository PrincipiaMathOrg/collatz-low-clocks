set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3300.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3300, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3300 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3300.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3300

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










/-- Cell 0 at j = 3300: u = 0 + 3300*2 = 6600, B = 3801682, arrivals 60/122. -/
theorem cell0_arrivals :
    iter 60 3801682 = 1 ∧ iter 122 34215137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3801682 ↔ P 34215137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3801682 = iter 121 34215137 := by
  decide +kernel
/-- Cell 1 at j = 3300: u = 1 + 3300*4 = 13201, B = 7603858, arrivals 58/161. -/
theorem cell1_arrivals :
    iter 58 7603858 = 1 ∧ iter 161 68434721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7603858 ↔ P 68434721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7603858 ≠ iter k 68434721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3300: u = 7 + 3300*8 = 26407, B = 15210514, arrivals 162/162. -/
theorem cell2_arrivals :
    iter 162 15210514 = 1 ∧ iter 162 136894625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15210514 ↔ P 136894625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 86933. -/
theorem cell2_meet : iter 55 15210514 = iter 55 136894625 := by
  decide +kernel
/-- Cell 3 at j = 3300: u = 11 + 3300*16 = 52811, B = 30419218, arrivals 239/239. -/
theorem cell3_arrivals :
    iter 239 30419218 = 1 ∧ iter 239 273772961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30419218 ↔ P 273772961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 7920335. -/
theorem cell3_meet : iter 59 30419218 = iter 59 273772961 := by
  decide +kernel
/-- Cell 4 at j = 3300: u = 19 + 3300*32 = 105619, B = 60836626, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 60836626 = 1 ∧ iter 99 547529633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60836626 ↔ P 547529633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 2283950. -/
theorem cell4_meet : iter 19 60836626 = iter 19 547529633 := by
  decide +kernel
/-- Cell 5 at j = 3300: u = 3 + 3300*64 = 211203, B = 121653010, arrivals 173/203. -/
theorem cell5_arrivals :
    iter 173 121653010 = 1 ∧ iter 203 1094877089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121653010 ↔ P 1094877089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 121653010 = iter 202 1094877089 := by
  decide +kernel
/-- Cell 6 at j = 3300: u = 99 + 3300*128 = 422499, B = 243359506, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 243359506 = 1 ∧ iter 131 2190235553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243359506 ↔ P 2190235553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 5781557. -/
theorem cell6_meet : iter 26 243359506 = iter 26 2190235553 := by
  decide +kernel
/-- Cell 7 at j = 3300: u = 35 + 3300*256 = 844835, B = 486625042, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 486625042 = 1 ∧ iter 167 4379625377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486625042 ↔ P 4379625377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48717452. -/
theorem cell7_meet : iter 16 486625042 = iter 16 4379625377 := by
  decide +kernel
/-- Cell 8 at j = 3300: u = 419 + 3300*512 = 1690019, B = 973451026, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 973451026 = 1 ∧ iter 130 8761059233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973451026 ↔ P 8761059233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 17344901. -/
theorem cell8_meet : iter 28 973451026 = iter 28 8761059233 := by
  decide +kernel
/-- Cell 9 at j = 3300: u = 675 + 3300*1024 = 3379875, B = 1946808082, arrivals 188/131. -/
theorem cell9_arrivals :
    iter 188 1946808082 = 1 ∧ iter 131 17521272737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1946808082 ↔ P 17521272737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1946808082 ≠ iter k 17521272737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3300: u = 163 + 3300*2048 = 6758563, B = 3892932370, arrivals 135/208. -/
theorem cell10_arrivals :
    iter 135 3892932370 = 1 ∧ iter 208 35036391329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3892932370 ↔ P 35036391329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3892932370 ≠ iter k 35036391329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3300: u = 1187 + 3300*4096 = 13517987, B = 7786360594, arrivals 274/71. -/
theorem cell11_arrivals :
    iter 274 7786360594 = 1 ∧ iter 71 70077245345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7786360594 ↔ P 70077245345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7786360594 ≠ iter k 70077245345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3300: u = 7331 + 3300*8192 = 27040931, B = 15575576338, arrivals 172/191. -/
theorem cell12_arrivals :
    iter 172 15575576338 = 1 ∧ iter 191 140180187041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15575576338 ↔ P 140180187041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15575576338 ≠ iter k 140180187041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3300: u = 3235 + 3300*16384 = 54070435, B = 31144570642, arrivals 276/173. -/
theorem cell13_arrivals :
    iter 276 31144570642 = 1 ∧ iter 173 280301135777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31144570642 ↔ P 280301135777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31144570642 ≠ iter k 280301135777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3300: u = 11427 + 3300*32768 = 108145827, B = 62291996434, arrivals 136/193. -/
theorem cell14_arrivals :
    iter 136 62291996434 = 1 ∧ iter 193 560627967905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62291996434 ↔ P 560627967905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62291996434 ≠ iter k 560627967905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3300: u = 27811 + 3300*131072 = 432565411, B = 249157676818, arrivals 122/176. -/
theorem cell16_arrivals :
    iter 122 249157676818 = 1 ∧ iter 176 2242419091361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249157676818 ↔ P 2242419091361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 249157676818 = iter 175 2242419091361 := by
  decide +kernel
/-- Cell 17 at j = 3300: u = 224419 + 3300*262144 = 865299619, B = 498412580626, arrivals 223/196. -/
theorem cell17_arrivals :
    iter 223 498412580626 = 1 ∧ iter 196 4485713225633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498412580626 ↔ P 4485713225633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 498412580626 ≠ iter k 4485713225633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3300: u = 93347 + 3300*524288 = 1730243747, B = 996620398354, arrivals 159/281. -/
theorem cell18_arrivals :
    iter 159 996620398354 = 1 ∧ iter 281 8969583585185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996620398354 ↔ P 8969583585185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 996620398354 = iter 280 8969583585185 := by
  decide +kernel
/-- Cell 28 at j = 3300: u = 409824419 + 3300*452984832 = 1495259770019, B = 861269627531026, arrivals 240/370. -/
theorem cell28_arrivals :
    iter 240 861269627531026 = 1 ∧ iter 370 7751426647779233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861269627531026 ↔ P 7751426647779233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 369, value 2. -/
theorem cell28_meet : iter 369 861269627531026 = iter 369 7751426647779233 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3300: [1, 9, 10, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7603858 ≠ iter k 68434721 ∧
    iter k 1946808082 ≠ iter k 17521272737 ∧
    iter k 3892932370 ≠ iter k 35036391329 ∧
    iter k 7786360594 ≠ iter k 70077245345 ∧
    iter k 15575576338 ≠ iter k 140180187041 ∧
    iter k 31144570642 ≠ iter k 280301135777 ∧
    iter k 62291996434 ≠ iter k 560627967905 ∧
    iter k 498412580626 ≠ iter k 4485713225633 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3300
