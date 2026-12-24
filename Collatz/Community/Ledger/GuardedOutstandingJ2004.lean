set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2004.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2004, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2004 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2004.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2004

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










/-- Cell 0 at j = 2004: u = 0 + 2004*2 = 4008, B = 2308690, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 2308690 = 1 ∧ iter 118 20778209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2308690 ↔ P 20778209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 98840. -/
theorem cell0_meet : iter 41 2308690 = iter 41 20778209 := by
  decide +kernel
/-- Cell 1 at j = 2004: u = 1 + 2004*4 = 8017, B = 4617874, arrivals 127/108. -/
theorem cell1_arrivals :
    iter 127 4617874 = 1 ∧ iter 108 41560865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4617874 ↔ P 41560865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4617874 ≠ iter k 41560865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2004: u = 7 + 2004*8 = 16039, B = 9238546, arrivals 128/147. -/
theorem cell2_arrivals :
    iter 128 9238546 = 1 ∧ iter 147 83146913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9238546 ↔ P 83146913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9238546 ≠ iter k 83146913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2004: u = 11 + 2004*16 = 32075, B = 18475282, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 18475282 = 1 ∧ iter 156 166277537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18475282 ↔ P 166277537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 833267. -/
theorem cell3_meet : iter 33 18475282 = iter 33 166277537 := by
  decide +kernel
/-- Cell 4 at j = 2004: u = 19 + 2004*32 = 64147, B = 36948754, arrivals 84/149. -/
theorem cell4_arrivals :
    iter 84 36948754 = 1 ∧ iter 149 332538785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36948754 ↔ P 332538785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36948754 ≠ iter k 332538785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2004: u = 3 + 2004*64 = 128259, B = 73877266, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 73877266 = 1 ∧ iter 142 664895393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73877266 ↔ P 664895393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 1982. -/
theorem cell5_meet : iter 77 73877266 = iter 77 664895393 := by
  decide +kernel
/-- Cell 6 at j = 2004: u = 99 + 2004*128 = 256611, B = 147808018, arrivals 151/159. -/
theorem cell6_arrivals :
    iter 151 147808018 = 1 ∧ iter 159 1330272161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147808018 ↔ P 1330272161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 147808018 = iter 158 1330272161 := by
  decide +kernel
/-- Cell 7 at j = 2004: u = 35 + 2004*256 = 513059, B = 295522066, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 295522066 = 1 ∧ iter 87 2659698593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295522066 ↔ P 2659698593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29585576. -/
theorem cell7_meet : iter 16 295522066 = iter 16 2659698593 := by
  decide +kernel
/-- Cell 8 at j = 2004: u = 419 + 2004*512 = 1026467, B = 591245074, arrivals 153/115. -/
theorem cell8_arrivals :
    iter 153 591245074 = 1 ∧ iter 115 5321205665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591245074 ↔ P 5321205665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 591245074 = iter 152 5321205665 := by
  decide +kernel
/-- Cell 9 at j = 2004: u = 675 + 2004*1024 = 2052771, B = 1182396178, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1182396178 = 1 ∧ iter 116 10641565601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182396178 ↔ P 10641565601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 9999011. -/
theorem cell9_meet : iter 37 1182396178 = iter 37 10641565601 := by
  decide +kernel
/-- Cell 10 at j = 2004: u = 163 + 2004*2048 = 4104355, B = 2364108562, arrivals 128/247. -/
theorem cell10_arrivals :
    iter 128 2364108562 = 1 ∧ iter 247 21276977057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2364108562 ↔ P 21276977057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2364108562 ≠ iter k 21276977057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2004: u = 1187 + 2004*4096 = 8209571, B = 4728712978, arrivals 248/148. -/
theorem cell11_arrivals :
    iter 248 4728712978 = 1 ∧ iter 148 42558416801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4728712978 ↔ P 42558416801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 247, value 2. -/
theorem cell11_meet : iter 247 4728712978 = iter 247 42558416801 := by
  decide +kernel
/-- Cell 12 at j = 2004: u = 7331 + 2004*8192 = 16424099, B = 9460281106, arrivals 133/260. -/
theorem cell12_arrivals :
    iter 133 9460281106 = 1 ∧ iter 260 85142529953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9460281106 ↔ P 85142529953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9460281106 ≠ iter k 85142529953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2004: u = 3235 + 2004*16384 = 32836771, B = 18913980178, arrivals 223/123. -/
theorem cell13_arrivals :
    iter 223 18913980178 = 1 ∧ iter 123 170225821601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18913980178 ↔ P 170225821601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 222, value 2. -/
theorem cell13_meet : iter 222 18913980178 = iter 222 170225821601 := by
  decide +kernel
/-- Cell 14 at j = 2004: u = 11427 + 2004*32768 = 65678499, B = 37830815506, arrivals 121/124. -/
theorem cell14_arrivals :
    iter 121 37830815506 = 1 ∧ iter 124 340477339553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37830815506 ↔ P 340477339553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37830815506 ≠ iter k 340477339553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2004: u = 27811 + 2004*131072 = 262696099, B = 151312953106, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 151312953106 = 1 ∧ iter 126 1361816577953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151312953106 ↔ P 1361816577953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 1014464. -/
theorem cell16_meet : iter 79 151312953106 = iter 79 1361816577953 := by
  decide +kernel
/-- Cell 17 at j = 2004: u = 224419 + 2004*262144 = 525560995, B = 302723133202, arrivals 124/189. -/
theorem cell17_arrivals :
    iter 124 302723133202 = 1 ∧ iter 189 2724508198817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302723133202 ↔ P 2724508198817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 302723133202 ≠ iter k 2724508198817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2004: u = 93347 + 2004*524288 = 1050766499, B = 605241503506, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 605241503506 = 1 ∧ iter 171 5447173531553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605241503506 ↔ P 5447173531553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 3377666. -/
theorem cell18_meet : iter 65 605241503506 = iter 65 5447173531553 := by
  decide +kernel
/-- Cell 28 at j = 2004: u = 409824419 + 2004*452984832 = 908191427747, B = 523118262382354, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 523118262382354 = 1 ∧ iter 271 4708064361441185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523118262382354 ↔ P 4708064361441185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 2189520767. -/
theorem cell28_meet : iter 67 523118262382354 = iter 67 4708064361441185 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2004: [1, 2, 4, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4617874 ≠ iter k 41560865 ∧
    iter k 9238546 ≠ iter k 83146913 ∧
    iter k 36948754 ≠ iter k 332538785 ∧
    iter k 2364108562 ≠ iter k 21276977057 ∧
    iter k 9460281106 ≠ iter k 85142529953 ∧
    iter k 37830815506 ≠ iter k 340477339553 ∧
    iter k 302723133202 ≠ iter k 2724508198817 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2004
