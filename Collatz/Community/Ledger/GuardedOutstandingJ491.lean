set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 491.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 491, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 491 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 491.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ491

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










/-- Cell 0 at j = 491: u = 0 + 491*2 = 982, B = 565714, arrivals 97/181. -/
theorem cell0_arrivals :
    iter 97 565714 = 1 ∧ iter 181 5091425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565714 ↔ P 5091425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 565714 = iter 180 5091425 := by
  decide +kernel
/-- Cell 1 at j = 491: u = 1 + 491*4 = 1965, B = 1131922, arrivals 163/90. -/
theorem cell1_arrivals :
    iter 163 1131922 = 1 ∧ iter 90 10187297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131922 ↔ P 10187297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1131922 ≠ iter k 10187297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 491: u = 7 + 491*8 = 3935, B = 2266642, arrivals 99/61. -/
theorem cell2_arrivals :
    iter 99 2266642 = 1 ∧ iter 61 20399777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2266642 ↔ P 20399777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 2. -/
theorem cell2_meet : iter 98 2266642 = iter 98 20399777 := by
  decide +kernel
/-- Cell 3 at j = 491: u = 11 + 491*16 = 7867, B = 4531474, arrivals 92/89. -/
theorem cell3_arrivals :
    iter 92 4531474 = 1 ∧ iter 89 40783265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4531474 ↔ P 40783265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4531474 ≠ iter k 40783265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 491: u = 19 + 491*32 = 15731, B = 9061138, arrivals 101/166. -/
theorem cell4_arrivals :
    iter 101 9061138 = 1 ∧ iter 166 81550241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9061138 ↔ P 81550241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9061138 ≠ iter k 81550241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 491: u = 3 + 491*64 = 31427, B = 18102034, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 18102034 = 1 ∧ iter 167 162918305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18102034 ↔ P 162918305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 2755460. -/
theorem cell5_meet : iter 36 18102034 = iter 36 162918305 := by
  decide +kernel
/-- Cell 6 at j = 491: u = 99 + 491*128 = 62947, B = 36257554, arrivals 103/95. -/
theorem cell6_arrivals :
    iter 103 36257554 = 1 ∧ iter 95 326317985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36257554 ↔ P 326317985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 2. -/
theorem cell6_meet : iter 102 36257554 = iter 102 326317985 := by
  decide +kernel
/-- Cell 7 at j = 491: u = 35 + 491*256 = 125731, B = 72421138, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 72421138 = 1 ∧ iter 169 651790241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72421138 ↔ P 651790241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 36704603. -/
theorem cell7_meet : iter 20 72421138 = iter 20 651790241 := by
  decide +kernel
/-- Cell 8 at j = 491: u = 419 + 491*512 = 251811, B = 145043218, arrivals 105/132. -/
theorem cell8_arrivals :
    iter 105 145043218 = 1 ∧ iter 132 1305388961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145043218 ↔ P 1305388961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 145043218 ≠ iter k 1305388961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 491: u = 675 + 491*1024 = 503459, B = 289992466, arrivals 106/133. -/
theorem cell9_arrivals :
    iter 106 289992466 = 1 ∧ iter 133 2609932193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289992466 ↔ P 2609932193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 289992466 ≠ iter k 2609932193 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 491: u = 163 + 491*2048 = 1005731, B = 579301138, arrivals 115/115. -/
theorem cell10_arrivals :
    iter 115 579301138 = 1 ∧ iter 115 5213710241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579301138 ↔ P 5213710241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 86114. -/
theorem cell10_meet : iter 46 579301138 = iter 46 5213710241 := by
  decide +kernel
/-- Cell 11 at j = 491: u = 1187 + 491*4096 = 2012323, B = 1159098130, arrivals 100/100. -/
theorem cell11_arrivals :
    iter 100 1159098130 = 1 ∧ iter 100 10431883169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159098130 ↔ P 10431883169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 81776. -/
theorem cell11_meet : iter 55 1159098130 = iter 55 10431883169 := by
  decide +kernel
/-- Cell 12 at j = 491: u = 7331 + 491*8192 = 4029603, B = 2321051410, arrivals 174/155. -/
theorem cell12_arrivals :
    iter 174 2321051410 = 1 ∧ iter 155 20889462689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2321051410 ↔ P 20889462689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2321051410 ≠ iter k 20889462689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 491: u = 3235 + 491*16384 = 8047779, B = 4635520786, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 4635520786 = 1 ∧ iter 156 41719687073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4635520786 ↔ P 41719687073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 9302483. -/
theorem cell13_meet : iter 47 4635520786 = iter 47 41719687073 := by
  decide +kernel
/-- Cell 14 at j = 491: u = 11427 + 491*32768 = 16100515, B = 9273896722, arrivals 241/195. -/
theorem cell14_arrivals :
    iter 241 9273896722 = 1 ∧ iter 195 83465070497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9273896722 ↔ P 83465070497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 9273896722 = iter 240 83465070497 := by
  decide +kernel
/-- Cell 16 at j = 491: u = 27811 + 491*131072 = 64384163, B = 37085277970, arrivals 159/124. -/
theorem cell16_arrivals :
    iter 159 37085277970 = 1 ∧ iter 124 333767501729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37085277970 ↔ P 333767501729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 37085277970 ≠ iter k 333767501729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 491: u = 224419 + 491*262144 = 128937123, B = 74267782930, arrivals 152/179. -/
theorem cell17_arrivals :
    iter 152 74267782930 = 1 ∧ iter 179 668410046369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74267782930 ↔ P 668410046369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 74267782930 ≠ iter k 668410046369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 491: u = 93347 + 491*524288 = 257518755, B = 148330802962, arrivals 191/191. -/
theorem cell18_arrivals :
    iter 191 148330802962 = 1 ∧ iter 191 1334977226657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148330802962 ↔ P 1334977226657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 11024729. -/
theorem cell18_meet : iter 47 148330802962 = iter 47 1334977226657 := by
  decide +kernel
/-- Cell 28 at j = 491: u = 409824419 + 491*452984832 = 222825376931, B = 128347417112338, arrivals 269/269. -/
theorem cell28_arrivals :
    iter 269 128347417112338 = 1 ∧ iter 269 1155126754011041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128347417112338 ↔ P 1155126754011041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 155, value 46154. -/
theorem cell28_meet : iter 155 128347417112338 = iter 155 1155126754011041 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 491: [1, 3, 4, 8, 9, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1131922 ≠ iter k 10187297 ∧
    iter k 4531474 ≠ iter k 40783265 ∧
    iter k 9061138 ≠ iter k 81550241 ∧
    iter k 145043218 ≠ iter k 1305388961 ∧
    iter k 289992466 ≠ iter k 2609932193 ∧
    iter k 2321051410 ≠ iter k 20889462689 ∧
    iter k 37085277970 ≠ iter k 333767501729 ∧
    iter k 74267782930 ≠ iter k 668410046369 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ491
