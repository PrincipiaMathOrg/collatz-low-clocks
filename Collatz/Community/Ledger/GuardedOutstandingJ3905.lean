set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3905.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3905, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3905 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3905.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3905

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










/-- Cell 0 at j = 3905: u = 0 + 3905*2 = 7810, B = 4498642, arrivals 165/76. -/
theorem cell0_arrivals :
    iter 165 4498642 = 1 ∧ iter 76 40487777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4498642 ↔ P 40487777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4498642 ≠ iter k 40487777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3905: u = 1 + 3905*4 = 15621, B = 8997778, arrivals 93/128. -/
theorem cell1_arrivals :
    iter 93 8997778 = 1 ∧ iter 128 80980001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8997778 ↔ P 80980001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8997778 ≠ iter k 80980001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3905: u = 7 + 3905*8 = 31247, B = 17998354, arrivals 167/113. -/
theorem cell2_arrivals :
    iter 167 17998354 = 1 ∧ iter 113 161985185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17998354 ↔ P 161985185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17998354 = iter 166 161985185 := by
  decide +kernel
/-- Cell 3 at j = 3905: u = 11 + 3905*16 = 62491, B = 35994898, arrivals 130/168. -/
theorem cell3_arrivals :
    iter 130 35994898 = 1 ∧ iter 168 323954081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35994898 ↔ P 323954081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 35994898 = iter 167 323954081 := by
  decide +kernel
/-- Cell 4 at j = 3905: u = 19 + 3905*32 = 124979, B = 71987986, arrivals 131/115. -/
theorem cell4_arrivals :
    iter 131 71987986 = 1 ∧ iter 115 647891873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71987986 ↔ P 647891873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 71987986 = iter 130 647891873 := by
  decide +kernel
/-- Cell 5 at j = 3905: u = 3 + 3905*64 = 249923, B = 143955730, arrivals 81/113. -/
theorem cell5_arrivals :
    iter 81 143955730 = 1 ∧ iter 113 1295601569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143955730 ↔ P 1295601569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 143955730 = iter 112 1295601569 := by
  decide +kernel
/-- Cell 6 at j = 3905: u = 99 + 3905*128 = 499939, B = 287964946, arrivals 171/114. -/
theorem cell6_arrivals :
    iter 171 287964946 = 1 ∧ iter 114 2591684513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287964946 ↔ P 2591684513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 287964946 ≠ iter k 2591684513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3905: u = 35 + 3905*256 = 999715, B = 575835922, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 575835922 = 1 ∧ iter 199 5182523297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575835922 ↔ P 5182523297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 86472920. -/
theorem cell7_meet : iter 17 575835922 = iter 17 5182523297 := by
  decide +kernel
/-- Cell 8 at j = 3905: u = 419 + 3905*512 = 1999779, B = 1151872786, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1151872786 = 1 ∧ iter 154 10366855073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151872786 ↔ P 10366855073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 218922770. -/
theorem cell8_meet : iter 23 1151872786 = iter 23 10366855073 := by
  decide +kernel
/-- Cell 9 at j = 3905: u = 675 + 3905*1024 = 3999395, B = 2303651602, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2303651602 = 1 ∧ iter 169 20732864417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2303651602 ↔ P 20732864417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 1523414. -/
theorem cell9_meet : iter 112 2303651602 = iter 112 20732864417 := by
  decide +kernel
/-- Cell 10 at j = 3905: u = 163 + 3905*2048 = 7997603, B = 4606619410, arrivals 175/175. -/
theorem cell10_arrivals :
    iter 175 4606619410 = 1 ∧ iter 175 41459574689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4606619410 ↔ P 41459574689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 47. -/
theorem cell10_meet : iter 109 4606619410 = iter 109 41459574689 := by
  decide +kernel
/-- Cell 11 at j = 3905: u = 1187 + 3905*4096 = 15996067, B = 9213734674, arrivals 103/157. -/
theorem cell11_arrivals :
    iter 103 9213734674 = 1 ∧ iter 157 82923612065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9213734674 ↔ P 82923612065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9213734674 = iter 156 82923612065 := by
  decide +kernel
/-- Cell 12 at j = 3905: u = 7331 + 3905*8192 = 31997091, B = 18430324498, arrivals 177/280. -/
theorem cell12_arrivals :
    iter 177 18430324498 = 1 ∧ iter 280 165872920481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18430324498 ↔ P 165872920481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18430324498 ≠ iter k 165872920481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3905: u = 3235 + 3905*16384 = 63982755, B = 36854066962, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 36854066962 = 1 ∧ iter 124 331686602657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36854066962 ↔ P 331686602657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 6581477. -/
theorem cell13_meet : iter 60 36854066962 = iter 60 331686602657 := by
  decide +kernel
/-- Cell 14 at j = 3905: u = 11427 + 3905*32768 = 127970467, B = 73710989074, arrivals 122/271. -/
theorem cell14_arrivals :
    iter 122 73710989074 = 1 ∧ iter 271 663398901665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73710989074 ↔ P 663398901665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73710989074 ≠ iter k 663398901665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3905: u = 27811 + 3905*131072 = 511863971, B = 294833647378, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 294833647378 = 1 ∧ iter 192 2653502826401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294833647378 ↔ P 2653502826401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 35580242. -/
theorem cell16_meet : iter 78 294833647378 = iter 78 2653502826401 := by
  decide +kernel
/-- Cell 17 at j = 3905: u = 224419 + 3905*262144 = 1023896739, B = 589764521746, arrivals 182/201. -/
theorem cell17_arrivals :
    iter 182 589764521746 = 1 ∧ iter 201 5307880695713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589764521746 ↔ P 5307880695713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 589764521746 ≠ iter k 5307880695713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3905: u = 93347 + 3905*524288 = 2047437987, B = 1179324280594, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 1179324280594 = 1 ∧ iter 145 10613918525345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179324280594 ↔ P 10613918525345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 221873195. -/
theorem cell18_meet : iter 52 1179324280594 = iter 52 10613918525345 := by
  decide +kernel
/-- Cell 28 at j = 3905: u = 409824419 + 3905*452984832 = 1769315593379, B = 1019125781786386, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 1019125781786386 = 1 ∧ iter 183 9172132036077473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019125781786386 ↔ P 9172132036077473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 10651895003. -/
theorem cell28_meet : iter 53 1019125781786386 = iter 53 9172132036077473 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3905: [0, 1, 6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4498642 ≠ iter k 40487777 ∧
    iter k 8997778 ≠ iter k 80980001 ∧
    iter k 287964946 ≠ iter k 2591684513 ∧
    iter k 18430324498 ≠ iter k 165872920481 ∧
    iter k 73710989074 ≠ iter k 663398901665 ∧
    iter k 589764521746 ≠ iter k 5307880695713 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3905
