set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2720.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2720, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2720 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2720.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2720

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










/-- Cell 0 at j = 2720: u = 0 + 2720*2 = 5440, B = 3133522, arrivals 147/74. -/
theorem cell0_arrivals :
    iter 147 3133522 = 1 ∧ iter 74 28201697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3133522 ↔ P 28201697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3133522 ≠ iter k 28201697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2720: u = 1 + 2720*4 = 10881, B = 6267538, arrivals 129/148. -/
theorem cell1_arrivals :
    iter 129 6267538 = 1 ∧ iter 148 56407841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6267538 ↔ P 56407841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6267538 ≠ iter k 56407841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2720: u = 7 + 2720*8 = 21767, B = 12537874, arrivals 130/119. -/
theorem cell2_arrivals :
    iter 130 12537874 = 1 ∧ iter 119 112840865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12537874 ↔ P 112840865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12537874 ≠ iter k 112840865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2720: u = 11 + 2720*16 = 43531, B = 25073938, arrivals 196/93. -/
theorem cell3_arrivals :
    iter 196 25073938 = 1 ∧ iter 93 225665441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25073938 ↔ P 225665441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25073938 ≠ iter k 225665441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2720: u = 19 + 2720*32 = 87059, B = 50146066, arrivals 151/159. -/
theorem cell4_arrivals :
    iter 151 50146066 = 1 ∧ iter 159 451314593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50146066 ↔ P 451314593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50146066 = iter 158 451314593 := by
  decide +kernel
/-- Cell 5 at j = 2720: u = 3 + 2720*64 = 174083, B = 100271890, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 100271890 = 1 ∧ iter 125 902447009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100271890 ↔ P 902447009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 38114975. -/
theorem cell5_meet : iter 22 100271890 = iter 22 902447009 := by
  decide +kernel
/-- Cell 6 at j = 2720: u = 99 + 2720*128 = 348259, B = 200597266, arrivals 107/153. -/
theorem cell6_arrivals :
    iter 107 200597266 = 1 ∧ iter 153 1805375393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200597266 ↔ P 1805375393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 152, value 2. -/
theorem cell6_meet : iter 152 200597266 = iter 152 1805375393 := by
  decide +kernel
/-- Cell 7 at j = 2720: u = 35 + 2720*256 = 696355, B = 401100562, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 401100562 = 1 ∧ iter 81 3609905057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401100562 ↔ P 3609905057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40155347. -/
theorem cell7_meet : iter 16 401100562 = iter 16 3609905057 := by
  decide +kernel
/-- Cell 8 at j = 2720: u = 419 + 2720*512 = 1393059, B = 802402066, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 802402066 = 1 ∧ iter 155 7221618593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802402066 ↔ P 7221618593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 60248108. -/
theorem cell8_meet : iter 18 802402066 = iter 18 7221618593 := by
  decide +kernel
/-- Cell 9 at j = 2720: u = 675 + 2720*1024 = 2785955, B = 1604710162, arrivals 99/183. -/
theorem cell9_arrivals :
    iter 99 1604710162 = 1 ∧ iter 183 14442391457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1604710162 ↔ P 14442391457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 1604710162 = iter 182 14442391457 := by
  decide +kernel
/-- Cell 10 at j = 2720: u = 163 + 2720*2048 = 5570723, B = 3208736530, arrivals 84/146. -/
theorem cell10_arrivals :
    iter 84 3208736530 = 1 ∧ iter 146 28878628769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3208736530 ↔ P 28878628769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3208736530 = iter 145 28878628769 := by
  decide +kernel
/-- Cell 11 at j = 2720: u = 1187 + 2720*4096 = 11142307, B = 6417968914, arrivals 101/131. -/
theorem cell11_arrivals :
    iter 101 6417968914 = 1 ∧ iter 131 57761720225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6417968914 ↔ P 57761720225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 6417968914 = iter 130 57761720225 := by
  decide +kernel
/-- Cell 12 at j = 2720: u = 7331 + 2720*8192 = 22289571, B = 12838792978, arrivals 140/205. -/
theorem cell12_arrivals :
    iter 140 12838792978 = 1 ∧ iter 205 115549136801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12838792978 ↔ P 115549136801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12838792978 ≠ iter k 115549136801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2720: u = 3235 + 2720*16384 = 44567715, B = 25671003922, arrivals 87/244. -/
theorem cell13_arrivals :
    iter 87 25671003922 = 1 ∧ iter 244 231039035297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25671003922 ↔ P 231039035297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25671003922 ≠ iter k 231039035297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2720: u = 11427 + 2720*32768 = 89140387, B = 51344862994, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 51344862994 = 1 ∧ iter 104 462103766945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51344862994 ↔ P 462103766945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 257304404. -/
theorem cell14_meet : iter 33 51344862994 = iter 33 462103766945 := by
  decide +kernel
/-- Cell 16 at j = 2720: u = 27811 + 2720*131072 = 356543651, B = 205369143058, arrivals 201/228. -/
theorem cell16_arrivals :
    iter 201 205369143058 = 1 ∧ iter 228 1848322287521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205369143058 ↔ P 1848322287521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 205369143058 ≠ iter k 1848322287521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2720: u = 224419 + 2720*262144 = 713256099, B = 410835513106, arrivals 164/210. -/
theorem cell17_arrivals :
    iter 164 410835513106 = 1 ∧ iter 210 3697519617953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410835513106 ↔ P 3697519617953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 410835513106 = iter 209 3697519617953 := by
  decide +kernel
/-- Cell 18 at j = 2720: u = 93347 + 2720*524288 = 1426156707, B = 821466263314, arrivals 249/249. -/
theorem cell18_arrivals :
    iter 249 821466263314 = 1 ∧ iter 249 7393196369825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821466263314 ↔ P 7393196369825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 128644130. -/
theorem cell18_meet : iter 38 821466263314 = iter 38 7393196369825 := by
  decide +kernel
/-- Cell 28 at j = 2720: u = 409824419 + 2720*452984832 = 1232528567459, B = 709936454856466, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 709936454856466 = 1 ∧ iter 197 6389428093708193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709936454856466 ↔ P 6389428093708193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 38. -/
theorem cell28_meet : iter 182 709936454856466 = iter 182 6389428093708193 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2720: [0, 1, 2, 3, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3133522 ≠ iter k 28201697 ∧
    iter k 6267538 ≠ iter k 56407841 ∧
    iter k 12537874 ≠ iter k 112840865 ∧
    iter k 25073938 ≠ iter k 225665441 ∧
    iter k 12838792978 ≠ iter k 115549136801 ∧
    iter k 25671003922 ≠ iter k 231039035297 ∧
    iter k 205369143058 ≠ iter k 1848322287521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2720
