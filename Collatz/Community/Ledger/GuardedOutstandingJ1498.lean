set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1498.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1498, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1498 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1498.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1498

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










/-- Cell 0 at j = 1498: u = 0 + 1498*2 = 2996, B = 1725778, arrivals 97/143. -/
theorem cell0_arrivals :
    iter 97 1725778 = 1 ∧ iter 143 15532001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1725778 ↔ P 15532001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1725778 = iter 142 15532001 := by
  decide +kernel
/-- Cell 1 at j = 1498: u = 1 + 1498*4 = 5993, B = 3452050, arrivals 106/106. -/
theorem cell1_arrivals :
    iter 106 3452050 = 1 ∧ iter 106 31068449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3452050 ↔ P 31068449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 525467. -/
theorem cell1_meet : iter 36 3452050 = iter 36 31068449 := by
  decide +kernel
/-- Cell 2 at j = 1498: u = 7 + 1498*8 = 11991, B = 6906898, arrivals 126/145. -/
theorem cell2_arrivals :
    iter 126 6906898 = 1 ∧ iter 145 62162081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6906898 ↔ P 62162081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6906898 ≠ iter k 62162081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1498: u = 11 + 1498*16 = 23979, B = 13811986, arrivals 127/108. -/
theorem cell3_arrivals :
    iter 127 13811986 = 1 ∧ iter 108 124307873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13811986 ↔ P 124307873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13811986 ≠ iter k 124307873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1498: u = 19 + 1498*32 = 47955, B = 27622162, arrivals 109/123. -/
theorem cell4_arrivals :
    iter 109 27622162 = 1 ∧ iter 123 248599457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27622162 ↔ P 248599457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 27622162 = iter 122 248599457 := by
  decide +kernel
/-- Cell 5 at j = 1498: u = 3 + 1498*64 = 95875, B = 55224082, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 55224082 = 1 ∧ iter 102 497016737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55224082 ↔ P 497016737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 76, value 2963. -/
theorem cell5_meet : iter 76 55224082 = iter 76 497016737 := by
  decide +kernel
/-- Cell 6 at j = 1498: u = 99 + 1498*128 = 191843, B = 110501650, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 110501650 = 1 ∧ iter 111 994514849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110501650 ↔ P 994514849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 3937826. -/
theorem cell6_meet : iter 27 110501650 = iter 27 994514849 := by
  decide +kernel
/-- Cell 7 at j = 1498: u = 35 + 1498*256 = 383523, B = 220909330, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 220909330 = 1 ∧ iter 77 1988183969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220909330 ↔ P 1988183969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 738029. -/
theorem cell7_meet : iter 32 220909330 = iter 32 1988183969 := by
  decide +kernel
/-- Cell 8 at j = 1498: u = 419 + 1498*512 = 767395, B = 442019602, arrivals 127/151. -/
theorem cell8_arrivals :
    iter 127 442019602 = 1 ∧ iter 151 3978176417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442019602 ↔ P 3978176417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 150, value 2. -/
theorem cell8_meet : iter 150 442019602 = iter 150 3978176417 := by
  decide +kernel
/-- Cell 9 at j = 1498: u = 675 + 1498*1024 = 1534627, B = 883945234, arrivals 128/190. -/
theorem cell9_arrivals :
    iter 128 883945234 = 1 ∧ iter 190 7955507105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883945234 ↔ P 7955507105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 883945234 = iter 189 7955507105 := by
  decide +kernel
/-- Cell 10 at j = 1498: u = 163 + 1498*2048 = 3068067, B = 1767206674, arrivals 77/107. -/
theorem cell10_arrivals :
    iter 77 1767206674 = 1 ∧ iter 107 15904860065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1767206674 ↔ P 15904860065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 2. -/
theorem cell10_meet : iter 106 1767206674 = iter 106 15904860065 := by
  decide +kernel
/-- Cell 11 at j = 1498: u = 1187 + 1498*4096 = 6136995, B = 3534909202, arrivals 130/108. -/
theorem cell11_arrivals :
    iter 130 3534909202 = 1 ∧ iter 108 31814182817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3534909202 ↔ P 31814182817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 3534909202 = iter 129 31814182817 := by
  decide +kernel
/-- Cell 12 at j = 1498: u = 7331 + 1498*8192 = 12278947, B = 7072673554, arrivals 117/239. -/
theorem cell12_arrivals :
    iter 117 7072673554 = 1 ∧ iter 239 63654061985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7072673554 ↔ P 63654061985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 238, value 2. -/
theorem cell12_meet : iter 238 7072673554 = iter 238 63654061985 := by
  decide +kernel
/-- Cell 13 at j = 1498: u = 3235 + 1498*16384 = 24546467, B = 14138765074, arrivals 259/164. -/
theorem cell13_arrivals :
    iter 259 14138765074 = 1 ∧ iter 164 127248885665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14138765074 ↔ P 127248885665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14138765074 ≠ iter k 127248885665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1498: u = 11427 + 1498*32768 = 49097891, B = 28280385298, arrivals 111/111. -/
theorem cell14_arrivals :
    iter 111 28280385298 = 1 ∧ iter 111 254523467681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28280385298 ↔ P 254523467681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 31601. -/
theorem cell14_meet : iter 80 28280385298 = iter 80 254523467681 := by
  decide +kernel
/-- Cell 16 at j = 1498: u = 27811 + 1498*131072 = 196373667, B = 113111232274, arrivals 121/121. -/
theorem cell16_arrivals :
    iter 121 113111232274 = 1 ∧ iter 121 1018001090465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113111232274 ↔ P 1018001090465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 9457904. -/
theorem cell16_meet : iter 50 113111232274 = iter 50 1018001090465 := by
  decide +kernel
/-- Cell 17 at j = 1498: u = 224419 + 1498*262144 = 392916131, B = 226319691538, arrivals 152/179. -/
theorem cell17_arrivals :
    iter 152 226319691538 = 1 ∧ iter 179 2036877223841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226319691538 ↔ P 2036877223841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 226319691538 ≠ iter k 2036877223841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1498: u = 93347 + 1498*524288 = 785476771, B = 452434620178, arrivals 123/153. -/
theorem cell18_arrivals :
    iter 123 452434620178 = 1 ∧ iter 153 4071911581601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452434620178 ↔ P 4071911581601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 452434620178 = iter 152 4071911581601 := by
  decide +kernel
/-- Cell 28 at j = 1498: u = 409824419 + 1498*452984832 = 678981102755, B = 391093115186962, arrivals 142/250. -/
theorem cell28_arrivals :
    iter 142 391093115186962 = 1 ∧ iter 250 3519838036682657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391093115186962 ↔ P 3519838036682657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 249, value 2. -/
theorem cell28_meet : iter 249 391093115186962 = iter 249 3519838036682657 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1498: [2, 3, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6906898 ≠ iter k 62162081 ∧
    iter k 13811986 ≠ iter k 124307873 ∧
    iter k 14138765074 ≠ iter k 127248885665 ∧
    iter k 226319691538 ≠ iter k 2036877223841 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1498
