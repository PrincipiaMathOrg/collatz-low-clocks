set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 449.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 449, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 449 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 449.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ449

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










/-- Cell 0 at j = 449: u = 0 + 449*2 = 898, B = 517330, arrivals 108/62. -/
theorem cell0_arrivals :
    iter 108 517330 = 1 ∧ iter 62 4655969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517330 ↔ P 4655969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 517330 = iter 107 4655969 := by
  decide +kernel
/-- Cell 1 at j = 449: u = 1 + 449*4 = 1797, B = 1035154, arrivals 90/128. -/
theorem cell1_arrivals :
    iter 90 1035154 = 1 ∧ iter 128 9316385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035154 ↔ P 9316385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 1035154 = iter 127 9316385 := by
  decide +kernel
/-- Cell 2 at j = 449: u = 7 + 449*8 = 3599, B = 2073106, arrivals 102/83. -/
theorem cell2_arrivals :
    iter 102 2073106 = 1 ∧ iter 83 18657953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2073106 ↔ P 18657953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2073106 ≠ iter k 18657953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 449: u = 11 + 449*16 = 7195, B = 4144402, arrivals 168/206. -/
theorem cell3_arrivals :
    iter 168 4144402 = 1 ∧ iter 206 37299617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4144402 ↔ P 37299617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 4144402 = iter 205 37299617 := by
  decide +kernel
/-- Cell 4 at j = 449: u = 19 + 449*32 = 14387, B = 8286994, arrivals 85/104. -/
theorem cell4_arrivals :
    iter 85 8286994 = 1 ∧ iter 104 74582945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8286994 ↔ P 74582945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8286994 ≠ iter k 74582945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 449: u = 3 + 449*64 = 28739, B = 16553746, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 16553746 = 1 ∧ iter 170 148983713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16553746 ↔ P 148983713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 30341. -/
theorem cell5_meet : iter 82 16553746 = iter 82 148983713 := by
  decide +kernel
/-- Cell 6 at j = 449: u = 99 + 449*128 = 57571, B = 33160978, arrivals 76/95. -/
theorem cell6_arrivals :
    iter 76 33160978 = 1 ∧ iter 95 298448801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33160978 ↔ P 298448801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 33160978 ≠ iter k 298448801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 449: u = 35 + 449*256 = 114979, B = 66227986, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 66227986 = 1 ∧ iter 153 596051873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66227986 ↔ P 596051873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 9945416. -/
theorem cell7_meet : iter 17 66227986 = iter 17 596051873 := by
  decide +kernel
/-- Cell 8 at j = 449: u = 419 + 449*512 = 230307, B = 132656914, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 132656914 = 1 ∧ iter 111 1193912225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132656914 ↔ P 1193912225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 709904. -/
theorem cell8_meet : iter 44 132656914 = iter 44 1193912225 := by
  decide +kernel
/-- Cell 9 at j = 449: u = 675 + 449*1024 = 460451, B = 265219858, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 265219858 = 1 ∧ iter 112 2386978721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265219858 ↔ P 2386978721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 37805393. -/
theorem cell9_meet : iter 25 265219858 = iter 25 2386978721 := by
  decide +kernel
/-- Cell 10 at j = 449: u = 163 + 449*2048 = 919715, B = 529755922, arrivals 99/175. -/
theorem cell10_arrivals :
    iter 99 529755922 = 1 ∧ iter 175 4767803297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529755922 ↔ P 4767803297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 529755922 = iter 174 4767803297 := by
  decide +kernel
/-- Cell 11 at j = 449: u = 1187 + 449*4096 = 1840291, B = 1060007698, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 1060007698 = 1 ∧ iter 119 9540069281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060007698 ↔ P 9540069281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 90, value 2531. -/
theorem cell11_meet : iter 90 1060007698 = iter 90 9540069281 := by
  decide +kernel
/-- Cell 12 at j = 449: u = 7331 + 449*8192 = 3685539, B = 2122870546, arrivals 112/196. -/
theorem cell12_arrivals :
    iter 112 2122870546 = 1 ∧ iter 196 19105834913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2122870546 ↔ P 19105834913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 2122870546 = iter 195 19105834913 := by
  decide +kernel
/-- Cell 13 at j = 449: u = 3235 + 449*16384 = 7359651, B = 4239159058, arrivals 178/186. -/
theorem cell13_arrivals :
    iter 178 4239159058 = 1 ∧ iter 186 38152431521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4239159058 ↔ P 38152431521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 4239159058 = iter 185 38152431521 := by
  decide +kernel
/-- Cell 14 at j = 449: u = 11427 + 449*32768 = 14724259, B = 8481173266, arrivals 152/263. -/
theorem cell14_arrivals :
    iter 152 8481173266 = 1 ∧ iter 263 76330559393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8481173266 ↔ P 76330559393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8481173266 ≠ iter k 76330559393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 449: u = 27811 + 449*131072 = 58879139, B = 33914384146, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 33914384146 = 1 ∧ iter 124 305229457313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33914384146 ↔ P 305229457313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 14162924. -/
theorem cell16_meet : iter 35 33914384146 = iter 35 305229457313 := by
  decide +kernel
/-- Cell 17 at j = 449: u = 224419 + 449*262144 = 117927075, B = 67925995282, arrivals 136/247. -/
theorem cell17_arrivals :
    iter 136 67925995282 = 1 ∧ iter 247 611333957537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67925995282 ↔ P 611333957537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 67925995282 ≠ iter k 611333957537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 449: u = 93347 + 449*524288 = 235498659, B = 135647227666, arrivals 107/191. -/
theorem cell18_arrivals :
    iter 107 135647227666 = 1 ∧ iter 191 1220825048993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135647227666 ↔ P 1220825048993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 135647227666 = iter 190 1220825048993 := by
  decide +kernel
/-- Cell 28 at j = 449: u = 409824419 + 449*452984832 = 203800013987, B = 117388808056594, arrivals 188/161. -/
theorem cell28_arrivals :
    iter 188 117388808056594 = 1 ∧ iter 161 1056499272509345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117388808056594 ↔ P 1056499272509345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 117388808056594 ≠ iter k 1056499272509345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 449: [2, 4, 6, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2073106 ≠ iter k 18657953 ∧
    iter k 8286994 ≠ iter k 74582945 ∧
    iter k 33160978 ≠ iter k 298448801 ∧
    iter k 8481173266 ≠ iter k 76330559393 ∧
    iter k 67925995282 ≠ iter k 611333957537 ∧
    iter k 117388808056594 ≠ iter k 1056499272509345 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ449
