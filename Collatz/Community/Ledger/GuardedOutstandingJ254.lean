set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 254.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 254, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 254 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 254.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ254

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










/-- Cell 0 at j = 254: u = 0 + 254*2 = 508, B = 292690, arrivals 66/85. -/
theorem cell0_arrivals :
    iter 66 292690 = 1 ∧ iter 85 2634209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292690 ↔ P 2634209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 292690 ≠ iter k 2634209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 254: u = 1 + 254*4 = 1017, B = 585874, arrivals 124/116. -/
theorem cell1_arrivals :
    iter 124 585874 = 1 ∧ iter 116 5272865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585874 ↔ P 5272865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 585874 = iter 123 5272865 := by
  decide +kernel
/-- Cell 2 at j = 254: u = 7 + 254*8 = 2039, B = 1174546, arrivals 52/171. -/
theorem cell2_arrivals :
    iter 52 1174546 = 1 ∧ iter 171 10570913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174546 ↔ P 10570913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1174546 ≠ iter k 10570913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 254: u = 11 + 254*16 = 4075, B = 2347282, arrivals 69/72. -/
theorem cell3_arrivals :
    iter 69 2347282 = 1 ∧ iter 72 21125537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2347282 ↔ P 21125537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2347282 ≠ iter k 21125537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 254: u = 19 + 254*32 = 8147, B = 4692754, arrivals 146/89. -/
theorem cell4_arrivals :
    iter 146 4692754 = 1 ∧ iter 89 42234785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4692754 ↔ P 42234785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4692754 ≠ iter k 42234785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 254: u = 3 + 254*64 = 16259, B = 9365266, arrivals 104/155. -/
theorem cell5_arrivals :
    iter 104 9365266 = 1 ∧ iter 155 84287393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9365266 ↔ P 84287393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9365266 ≠ iter k 84287393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 254: u = 99 + 254*128 = 32611, B = 18784018, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 18784018 = 1 ∧ iter 129 169056161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18784018 ↔ P 169056161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 94133. -/
theorem cell6_meet : iter 33 18784018 = iter 33 169056161 := by
  decide +kernel
/-- Cell 7 at j = 254: u = 35 + 254*256 = 65059, B = 37474066, arrivals 130/92. -/
theorem cell7_arrivals :
    iter 130 37474066 = 1 ∧ iter 92 337266593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37474066 ↔ P 337266593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 129, value 2. -/
theorem cell7_meet : iter 129 37474066 = iter 129 337266593 := by
  decide +kernel
/-- Cell 8 at j = 254: u = 419 + 254*512 = 130467, B = 75149074, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 75149074 = 1 ∧ iter 131 676341665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75149074 ↔ P 676341665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 8463818. -/
theorem cell8_meet : iter 19 75149074 = iter 19 676341665 := by
  decide +kernel
/-- Cell 9 at j = 254: u = 675 + 254*1024 = 260771, B = 150204178, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 150204178 = 1 ∧ iter 140 1351837601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150204178 ↔ P 1351837601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 611084. -/
theorem cell9_meet : iter 65 150204178 = iter 65 1351837601 := by
  decide +kernel
/-- Cell 10 at j = 254: u = 163 + 254*2048 = 520355, B = 299724562, arrivals 198/160. -/
theorem cell10_arrivals :
    iter 198 299724562 = 1 ∧ iter 160 2697521057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299724562 ↔ P 2697521057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 299724562 = iter 197 2697521057 := by
  decide +kernel
/-- Cell 11 at j = 254: u = 1187 + 254*4096 = 1041571, B = 599944978, arrivals 96/194. -/
theorem cell11_arrivals :
    iter 96 599944978 = 1 ∧ iter 194 5399504801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599944978 ↔ P 5399504801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 599944978 = iter 193 5399504801 := by
  decide +kernel
/-- Cell 12 at j = 254: u = 7331 + 254*8192 = 2088099, B = 1202745106, arrivals 124/200. -/
theorem cell12_arrivals :
    iter 124 1202745106 = 1 ∧ iter 200 10824705953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202745106 ↔ P 10824705953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 1202745106 = iter 199 10824705953 := by
  decide +kernel
/-- Cell 13 at j = 254: u = 3235 + 254*16384 = 4164771, B = 2398908178, arrivals 112/128. -/
theorem cell13_arrivals :
    iter 112 2398908178 = 1 ∧ iter 128 21590173601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2398908178 ↔ P 21590173601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 2. -/
theorem cell13_meet : iter 127 2398908178 = iter 127 21590173601 := by
  decide +kernel
/-- Cell 14 at j = 254: u = 11427 + 254*32768 = 8334499, B = 4800671506, arrivals 145/129. -/
theorem cell14_arrivals :
    iter 145 4800671506 = 1 ∧ iter 129 43206043553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4800671506 ↔ P 43206043553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 4800671506 = iter 144 43206043553 := by
  decide +kernel
/-- Cell 16 at j = 254: u = 27811 + 254*131072 = 33320099, B = 19192377106, arrivals 131/101. -/
theorem cell16_arrivals :
    iter 131 19192377106 = 1 ∧ iter 101 172731393953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19192377106 ↔ P 172731393953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 2. -/
theorem cell16_meet : iter 130 19192377106 = iter 130 172731393953 := by
  decide +kernel
/-- Cell 17 at j = 254: u = 224419 + 254*262144 = 66808995, B = 38481981202, arrivals 148/205. -/
theorem cell17_arrivals :
    iter 148 38481981202 = 1 ∧ iter 205 346337830817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38481981202 ↔ P 346337830817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 38481981202 ≠ iter k 346337830817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 254: u = 93347 + 254*524288 = 133262499, B = 76759199506, arrivals 206/117. -/
theorem cell18_arrivals :
    iter 206 76759199506 = 1 ∧ iter 117 690832795553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76759199506 ↔ P 690832795553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 76759199506 ≠ iter k 690832795553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 254: u = 409824419 + 254*452984832 = 115467971747, B = 66509551726354, arrivals 211/192. -/
theorem cell28_arrivals :
    iter 211 66509551726354 = 1 ∧ iter 192 598585965537185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66509551726354 ↔ P 598585965537185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 66509551726354 ≠ iter k 598585965537185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 254: [0, 2, 3, 4, 5, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 292690 ≠ iter k 2634209 ∧
    iter k 1174546 ≠ iter k 10570913 ∧
    iter k 2347282 ≠ iter k 21125537 ∧
    iter k 4692754 ≠ iter k 42234785 ∧
    iter k 9365266 ≠ iter k 84287393 ∧
    iter k 38481981202 ≠ iter k 346337830817 ∧
    iter k 76759199506 ≠ iter k 690832795553 ∧
    iter k 66509551726354 ≠ iter k 598585965537185 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ254
