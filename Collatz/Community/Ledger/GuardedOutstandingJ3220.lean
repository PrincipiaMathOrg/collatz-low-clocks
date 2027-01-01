set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3220.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3220, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3220 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3220.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3220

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










/-- Cell 0 at j = 3220: u = 0 + 3220*2 = 6440, B = 3709522, arrivals 76/160. -/
theorem cell0_arrivals :
    iter 76 3709522 = 1 ∧ iter 160 33385697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3709522 ↔ P 33385697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3709522 = iter 159 33385697 := by
  decide +kernel
/-- Cell 1 at j = 3220: u = 1 + 3220*4 = 12881, B = 7419538, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7419538 = 1 ∧ iter 134 66775841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7419538 ↔ P 66775841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 125. -/
theorem cell1_meet : iter 65 7419538 = iter 65 66775841 := by
  decide +kernel
/-- Cell 2 at j = 3220: u = 7 + 3220*8 = 25767, B = 14841874, arrivals 143/154. -/
theorem cell2_arrivals :
    iter 143 14841874 = 1 ∧ iter 154 133576865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14841874 ↔ P 133576865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14841874 ≠ iter k 133576865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3220: u = 11 + 3220*16 = 51531, B = 29681938, arrivals 98/144. -/
theorem cell3_arrivals :
    iter 98 29681938 = 1 ∧ iter 144 267137441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29681938 ↔ P 267137441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 29681938 = iter 143 267137441 := by
  decide +kernel
/-- Cell 4 at j = 3220: u = 19 + 3220*32 = 103059, B = 59362066, arrivals 137/145. -/
theorem cell4_arrivals :
    iter 137 59362066 = 1 ∧ iter 145 534258593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59362066 ↔ P 534258593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 59362066 = iter 144 534258593 := by
  decide +kernel
/-- Cell 5 at j = 3220: u = 3 + 3220*64 = 206083, B = 118703890, arrivals 138/100. -/
theorem cell5_arrivals :
    iter 138 118703890 = 1 ∧ iter 100 1068335009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118703890 ↔ P 1068335009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 118703890 = iter 137 1068335009 := by
  decide +kernel
/-- Cell 6 at j = 3220: u = 99 + 3220*128 = 412259, B = 237461266, arrivals 82/147. -/
theorem cell6_arrivals :
    iter 82 237461266 = 1 ∧ iter 147 2137151393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237461266 ↔ P 2137151393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237461266 ≠ iter k 2137151393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3220: u = 35 + 3220*256 = 824355, B = 474828562, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 474828562 = 1 ∧ iter 167 4273457057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474828562 ↔ P 4273457057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47536472. -/
theorem cell7_meet : iter 16 474828562 = iter 16 4273457057 := by
  decide +kernel
/-- Cell 8 at j = 3220: u = 419 + 3220*512 = 1649059, B = 949858066, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 949858066 = 1 ∧ iter 149 8548722593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949858066 ↔ P 8548722593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 106, value 2045. -/
theorem cell8_meet : iter 106 949858066 = iter 106 8548722593 := by
  decide +kernel
/-- Cell 9 at j = 3220: u = 675 + 3220*1024 = 3297955, B = 1899622162, arrivals 104/142. -/
theorem cell9_arrivals :
    iter 104 1899622162 = 1 ∧ iter 142 17096599457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1899622162 ↔ P 17096599457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1899622162 = iter 141 17096599457 := by
  decide +kernel
/-- Cell 10 at j = 3220: u = 163 + 3220*2048 = 6594723, B = 3798560530, arrivals 86/208. -/
theorem cell10_arrivals :
    iter 86 3798560530 = 1 ∧ iter 208 34187044769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3798560530 ↔ P 34187044769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3798560530 = iter 207 34187044769 := by
  decide +kernel
/-- Cell 11 at j = 3220: u = 1187 + 3220*4096 = 13190307, B = 7597616914, arrivals 171/228. -/
theorem cell11_arrivals :
    iter 171 7597616914 = 1 ∧ iter 228 68378552225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7597616914 ↔ P 68378552225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7597616914 ≠ iter k 68378552225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3220: u = 7331 + 3220*8192 = 26385571, B = 15198088978, arrivals 164/153. -/
theorem cell12_arrivals :
    iter 164 15198088978 = 1 ∧ iter 153 136782800801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15198088978 ↔ P 136782800801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15198088978 ≠ iter k 136782800801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3220: u = 3235 + 3220*16384 = 52759715, B = 30389595922, arrivals 154/211. -/
theorem cell13_arrivals :
    iter 154 30389595922 = 1 ∧ iter 211 273506363297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30389595922 ↔ P 273506363297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30389595922 ≠ iter k 273506363297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3220: u = 11427 + 3220*32768 = 105524387, B = 60782046994, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 60782046994 = 1 ∧ iter 147 547038422945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60782046994 ↔ P 547038422945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 10892. -/
theorem cell14_meet : iter 108 60782046994 = iter 108 547038422945 := by
  decide +kernel
/-- Cell 16 at j = 3220: u = 27811 + 3220*131072 = 422079651, B = 243117879058, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 243117879058 = 1 ∧ iter 95 2188060911521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243117879058 ↔ P 2188060911521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 64248194. -/
theorem cell16_meet : iter 42 243117879058 = iter 42 2188060911521 := by
  decide +kernel
/-- Cell 17 at j = 3220: u = 224419 + 3220*262144 = 844328099, B = 486332985106, arrivals 215/131. -/
theorem cell17_arrivals :
    iter 215 486332985106 = 1 ∧ iter 131 4376996865953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486332985106 ↔ P 4376996865953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 486332985106 = iter 214 4376996865953 := by
  decide +kernel
/-- Cell 18 at j = 3220: u = 93347 + 3220*524288 = 1688300707, B = 972461207314, arrivals 159/281. -/
theorem cell18_arrivals :
    iter 159 972461207314 = 1 ∧ iter 281 8752150865825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972461207314 ↔ P 8752150865825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 972461207314 = iter 280 8752150865825 := by
  decide +kernel
/-- Cell 28 at j = 3220: u = 409824419 + 3220*452984832 = 1459020983459, B = 840396086472466, arrivals 313/313. -/
theorem cell28_arrivals :
    iter 313 840396086472466 = 1 ∧ iter 313 7563564778252193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840396086472466 ↔ P 7563564778252193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 114095449982. -/
theorem cell28_meet : iter 81 840396086472466 = iter 81 7563564778252193 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3220: [2, 6, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14841874 ≠ iter k 133576865 ∧
    iter k 237461266 ≠ iter k 2137151393 ∧
    iter k 7597616914 ≠ iter k 68378552225 ∧
    iter k 15198088978 ≠ iter k 136782800801 ∧
    iter k 30389595922 ≠ iter k 273506363297 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3220
