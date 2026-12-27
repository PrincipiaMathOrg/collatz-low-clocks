set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2979.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2979, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2979 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2979.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2979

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










/-- Cell 0 at j = 2979: u = 0 + 2979*2 = 5958, B = 3431890, arrivals 155/79. -/
theorem cell0_arrivals :
    iter 155 3431890 = 1 ∧ iter 79 30887009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3431890 ↔ P 30887009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3431890 = iter 154 30887009 := by
  decide +kernel
/-- Cell 1 at j = 2979: u = 1 + 2979*4 = 11917, B = 6864274, arrivals 80/164. -/
theorem cell1_arrivals :
    iter 80 6864274 = 1 ∧ iter 164 61778465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6864274 ↔ P 61778465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6864274 = iter 163 61778465 := by
  decide +kernel
/-- Cell 2 at j = 2979: u = 7 + 2979*8 = 23839, B = 13731346, arrivals 165/81. -/
theorem cell2_arrivals :
    iter 165 13731346 = 1 ∧ iter 81 123582113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13731346 ↔ P 123582113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13731346 = iter 164 123582113 := by
  decide +kernel
/-- Cell 3 at j = 2979: u = 11 + 2979*16 = 47675, B = 27460882, arrivals 90/142. -/
theorem cell3_arrivals :
    iter 90 27460882 = 1 ∧ iter 142 247147937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27460882 ↔ P 247147937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 27460882 = iter 141 247147937 := by
  decide +kernel
/-- Cell 4 at j = 2979: u = 19 + 2979*32 = 95347, B = 54919954, arrivals 75/129. -/
theorem cell4_arrivals :
    iter 75 54919954 = 1 ∧ iter 129 494279585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54919954 ↔ P 494279585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 54919954 = iter 128 494279585 := by
  decide +kernel
/-- Cell 5 at j = 2979: u = 3 + 2979*64 = 190659, B = 109819666, arrivals 233/187. -/
theorem cell5_arrivals :
    iter 233 109819666 = 1 ∧ iter 187 988376993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109819666 ↔ P 988376993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 232, value 2. -/
theorem cell5_meet : iter 232 109819666 = iter 232 988376993 := by
  decide +kernel
/-- Cell 6 at j = 2979: u = 99 + 2979*128 = 381411, B = 219692818, arrivals 131/145. -/
theorem cell6_arrivals :
    iter 131 219692818 = 1 ∧ iter 145 1977235361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219692818 ↔ P 1977235361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 219692818 = iter 144 1977235361 := by
  decide +kernel
/-- Cell 7 at j = 2979: u = 35 + 2979*256 = 762659, B = 439291666, arrivals 159/162. -/
theorem cell7_arrivals :
    iter 159 439291666 = 1 ∧ iter 162 3953624993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439291666 ↔ P 3953624993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 439291666 ≠ iter k 3953624993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2979: u = 419 + 2979*512 = 1525667, B = 878784274, arrivals 133/171. -/
theorem cell8_arrivals :
    iter 133 878784274 = 1 ∧ iter 171 7909058465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878784274 ↔ P 7909058465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 878784274 = iter 170 7909058465 := by
  decide +kernel
/-- Cell 9 at j = 2979: u = 675 + 2979*1024 = 3051171, B = 1757474578, arrivals 164/180. -/
theorem cell9_arrivals :
    iter 164 1757474578 = 1 ∧ iter 180 15817271201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1757474578 ↔ P 15817271201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1757474578 = iter 179 15817271201 := by
  decide +kernel
/-- Cell 10 at j = 2979: u = 163 + 2979*2048 = 6101155, B = 3514265362, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 3514265362 = 1 ∧ iter 97 31628388257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3514265362 ↔ P 31628388257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 661160. -/
theorem cell10_meet : iter 52 3514265362 = iter 52 31628388257 := by
  decide +kernel
/-- Cell 11 at j = 2979: u = 1187 + 2979*4096 = 12203171, B = 7029026578, arrivals 136/239. -/
theorem cell11_arrivals :
    iter 136 7029026578 = 1 ∧ iter 239 63261239201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7029026578 ↔ P 63261239201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7029026578 ≠ iter k 63261239201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2979: u = 7331 + 2979*8192 = 24411299, B = 14060908306, arrivals 175/137. -/
theorem cell12_arrivals :
    iter 175 14060908306 = 1 ∧ iter 137 126548174753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14060908306 ↔ P 126548174753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 14060908306 = iter 174 126548174753 := by
  decide +kernel
/-- Cell 13 at j = 2979: u = 3235 + 2979*16384 = 48811171, B = 28115234578, arrivals 168/138. -/
theorem cell13_arrivals :
    iter 168 28115234578 = 1 ∧ iter 138 253037111201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28115234578 ↔ P 253037111201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 28115234578 = iter 167 253037111201 := by
  decide +kernel
/-- Cell 14 at j = 2979: u = 11427 + 2979*32768 = 97627299, B = 56233324306, arrivals 169/139. -/
theorem cell14_arrivals :
    iter 169 56233324306 = 1 ∧ iter 139 506099918753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56233324306 ↔ P 506099918753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 56233324306 = iter 168 506099918753 := by
  decide +kernel
/-- Cell 16 at j = 2979: u = 27811 + 2979*131072 = 390491299, B = 224922988306, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 224922988306 = 1 ∧ iter 141 2024306894753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224922988306 ↔ P 2024306894753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 667944353. -/
theorem cell16_meet : iter 29 224922988306 = iter 29 2024306894753 := by
  decide +kernel
/-- Cell 17 at j = 2979: u = 224419 + 2979*262144 = 781151395, B = 449943203602, arrivals 180/264. -/
theorem cell17_arrivals :
    iter 180 449943203602 = 1 ∧ iter 264 4049488832417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449943203602 ↔ P 4049488832417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 449943203602 = iter 263 4049488832417 := by
  decide +kernel
/-- Cell 18 at j = 2979: u = 93347 + 2979*524288 = 1561947299, B = 899681644306, arrivals 143/227. -/
theorem cell18_arrivals :
    iter 143 899681644306 = 1 ∧ iter 227 8097134798753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899681644306 ↔ P 8097134798753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 899681644306 = iter 226 8097134798753 := by
  decide +kernel
/-- Cell 28 at j = 2979: u = 409824419 + 2979*452984832 = 1349851638947, B = 777514544033554, arrivals 251/259. -/
theorem cell28_arrivals :
    iter 251 777514544033554 = 1 ∧ iter 259 6997630896301985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777514544033554 ↔ P 6997630896301985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 777514544033554 = iter 258 6997630896301985 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2979: [7, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 439291666 ≠ iter k 3953624993 ∧
    iter k 7029026578 ≠ iter k 63261239201 :=
  ⟨cell7_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2979
