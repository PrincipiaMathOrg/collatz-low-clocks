set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2873.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2873, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2873 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2873.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2873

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










/-- Cell 0 at j = 2873: u = 0 + 2873*2 = 5746, B = 3309778, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 3309778 = 1 ∧ iter 117 29788001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3309778 ↔ P 29788001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 20. -/
theorem cell0_meet : iter 111 3309778 = iter 111 29788001 := by
  decide +kernel
/-- Cell 1 at j = 2873: u = 1 + 2873*4 = 11493, B = 6620050, arrivals 64/126. -/
theorem cell1_arrivals :
    iter 64 6620050 = 1 ∧ iter 126 59580449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6620050 ↔ P 59580449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6620050 = iter 125 59580449 := by
  decide +kernel
/-- Cell 2 at j = 2873: u = 7 + 2873*8 = 22991, B = 13242898, arrivals 100/268. -/
theorem cell2_arrivals :
    iter 100 13242898 = 1 ∧ iter 268 119186081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13242898 ↔ P 119186081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 267, value 2. -/
theorem cell2_meet : iter 267 13242898 = iter 267 119186081 := by
  decide +kernel
/-- Cell 3 at j = 2873: u = 11 + 2873*16 = 45979, B = 26483986, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 26483986 = 1 ∧ iter 101 238355873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26483986 ↔ P 238355873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 38. -/
theorem cell3_meet : iter 86 26483986 = iter 86 238355873 := by
  decide +kernel
/-- Cell 4 at j = 2873: u = 19 + 2873*32 = 91955, B = 52966162, arrivals 129/67. -/
theorem cell4_arrivals :
    iter 129 52966162 = 1 ∧ iter 67 476695457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52966162 ↔ P 476695457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 52966162 = iter 128 476695457 := by
  decide +kernel
/-- Cell 5 at j = 2873: u = 3 + 2873*64 = 183875, B = 105912082, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 105912082 = 1 ∧ iter 130 953208737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105912082 ↔ P 953208737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 33968450. -/
theorem cell5_meet : iter 27 105912082 = iter 27 953208737 := by
  decide +kernel
/-- Cell 6 at j = 2873: u = 99 + 2873*128 = 367843, B = 211877650, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 211877650 = 1 ∧ iter 161 1906898849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211877650 ↔ P 1906898849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 23863151. -/
theorem cell6_meet : iter 19 211877650 = iter 19 1906898849 := by
  decide +kernel
/-- Cell 7 at j = 2873: u = 35 + 2873*256 = 735523, B = 423661330, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 423661330 = 1 ∧ iter 108 3812951969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423661330 ↔ P 3812951969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 63620957. -/
theorem cell7_meet : iter 17 423661330 = iter 17 3812951969 := by
  decide +kernel
/-- Cell 8 at j = 2873: u = 419 + 2873*512 = 1471395, B = 847523602, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 847523602 = 1 ∧ iter 106 7627712417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847523602 ↔ P 7627712417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 63, value 18920. -/
theorem cell8_meet : iter 63 847523602 = iter 63 7627712417 := by
  decide +kernel
/-- Cell 9 at j = 2873: u = 675 + 2873*1024 = 2942627, B = 1694953234, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1694953234 = 1 ∧ iter 145 15254579105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1694953234 ↔ P 15254579105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 94484. -/
theorem cell9_meet : iter 49 1694953234 = iter 49 15254579105 := by
  decide +kernel
/-- Cell 10 at j = 2873: u = 163 + 2873*2048 = 5884067, B = 3389222674, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 3389222674 = 1 ∧ iter 108 30503004065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3389222674 ↔ P 30503004065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 7094. -/
theorem cell10_meet : iter 68 3389222674 = iter 68 30503004065 := by
  decide +kernel
/-- Cell 11 at j = 2873: u = 1187 + 2873*4096 = 11768995, B = 6778941202, arrivals 136/109. -/
theorem cell11_arrivals :
    iter 136 6778941202 = 1 ∧ iter 109 61010470817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6778941202 ↔ P 61010470817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6778941202 ≠ iter k 61010470817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2873: u = 7331 + 2873*8192 = 23542947, B = 13560737554, arrivals 140/354. -/
theorem cell12_arrivals :
    iter 140 13560737554 = 1 ∧ iter 354 122046637985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13560737554 ↔ P 122046637985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 353, value 2. -/
theorem cell12_meet : iter 353 13560737554 = iter 353 122046637985 := by
  decide +kernel
/-- Cell 13 at j = 2873: u = 3235 + 2873*16384 = 47074467, B = 27114893074, arrivals 130/176. -/
theorem cell13_arrivals :
    iter 130 27114893074 = 1 ∧ iter 176 244034037665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27114893074 ↔ P 244034037665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27114893074 = iter 175 244034037665 := by
  decide +kernel
/-- Cell 14 at j = 2873: u = 11427 + 2873*32768 = 94153891, B = 54232641298, arrivals 150/280. -/
theorem cell14_arrivals :
    iter 150 54232641298 = 1 ∧ iter 280 488093771681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54232641298 ↔ P 488093771681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 279, value 2. -/
theorem cell14_meet : iter 279 54232641298 = iter 279 488093771681 := by
  decide +kernel
/-- Cell 16 at j = 2873: u = 27811 + 2873*131072 = 376597667, B = 216920256274, arrivals 179/117. -/
theorem cell16_arrivals :
    iter 179 216920256274 = 1 ∧ iter 117 1952282306465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216920256274 ↔ P 1952282306465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 216920256274 = iter 178 1952282306465 := by
  decide +kernel
/-- Cell 17 at j = 2873: u = 224419 + 2873*262144 = 753364131, B = 433937739538, arrivals 180/142. -/
theorem cell17_arrivals :
    iter 180 433937739538 = 1 ∧ iter 142 3905439655841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433937739538 ↔ P 3905439655841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 433937739538 = iter 179 3905439655841 := by
  decide +kernel
/-- Cell 18 at j = 2873: u = 93347 + 2873*524288 = 1506372771, B = 867670716178, arrivals 119/143. -/
theorem cell18_arrivals :
    iter 119 867670716178 = 1 ∧ iter 143 7809036445601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867670716178 ↔ P 7809036445601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 867670716178 = iter 142 7809036445601 := by
  decide +kernel
/-- Cell 28 at j = 2873: u = 409824419 + 2873*452984832 = 1301835246755, B = 749857102130962, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 749857102130962 = 1 ∧ iter 224 6748713919178657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749857102130962 ↔ P 6748713919178657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 8728013. -/
theorem cell28_meet : iter 85 749857102130962 = iter 85 6748713919178657 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 2873: [11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6778941202 ≠ iter k 61010470817 :=
  cell11_never_meet k

end GuardedOutstandingJ2873
