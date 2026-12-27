set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3230.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3230, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3230 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3230.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3230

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










/-- Cell 0 at j = 3230: u = 0 + 3230*2 = 6460, B = 3721042, arrivals 152/95. -/
theorem cell0_arrivals :
    iter 152 3721042 = 1 ∧ iter 95 33489377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3721042 ↔ P 33489377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3721042 ≠ iter k 33489377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3230: u = 1 + 3230*4 = 12921, B = 7442578, arrivals 153/107. -/
theorem cell1_arrivals :
    iter 153 7442578 = 1 ∧ iter 107 66983201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7442578 ↔ P 66983201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7442578 = iter 152 66983201 := by
  decide +kernel
/-- Cell 2 at j = 3230: u = 7 + 3230*8 = 25847, B = 14887954, arrivals 97/181. -/
theorem cell2_arrivals :
    iter 97 14887954 = 1 ∧ iter 181 133991585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14887954 ↔ P 133991585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 14887954 = iter 180 133991585 := by
  decide +kernel
/-- Cell 3 at j = 3230: u = 11 + 3230*16 = 51691, B = 29774098, arrivals 155/98. -/
theorem cell3_arrivals :
    iter 155 29774098 = 1 ∧ iter 98 267966881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29774098 ↔ P 267966881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29774098 ≠ iter k 267966881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3230: u = 19 + 3230*32 = 103379, B = 59546386, arrivals 110/99. -/
theorem cell4_arrivals :
    iter 110 59546386 = 1 ∧ iter 99 535917473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59546386 ↔ P 535917473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59546386 ≠ iter k 535917473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3230: u = 3 + 3230*64 = 206723, B = 119072530, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 119072530 = 1 ∧ iter 100 1071652769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119072530 ↔ P 1071652769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 22403. -/
theorem cell5_meet : iter 52 119072530 = iter 52 1071652769 := by
  decide +kernel
/-- Cell 6 at j = 3230: u = 99 + 3230*128 = 413539, B = 238198546, arrivals 177/101. -/
theorem cell6_arrivals :
    iter 177 238198546 = 1 ∧ iter 101 2143786913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238198546 ↔ P 2143786913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 238198546 = iter 176 2143786913 := by
  decide +kernel
/-- Cell 7 at j = 3230: u = 35 + 3230*256 = 826915, B = 476303122, arrivals 140/113. -/
theorem cell7_arrivals :
    iter 140 476303122 = 1 ∧ iter 113 4286728097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476303122 ↔ P 4286728097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 476303122 ≠ iter k 4286728097 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3230: u = 419 + 3230*512 = 1654179, B = 952807186, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 952807186 = 1 ∧ iter 103 8575264673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952807186 ↔ P 8575264673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 107311844. -/
theorem cell8_meet : iter 19 952807186 = iter 19 8575264673 := by
  decide +kernel
/-- Cell 9 at j = 3230: u = 675 + 3230*1024 = 3308195, B = 1905520402, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1905520402 = 1 ∧ iter 161 17149683617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1905520402 ↔ P 17149683617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 4259. -/
theorem cell9_meet : iter 79 1905520402 = iter 79 17149683617 := by
  decide +kernel
/-- Cell 10 at j = 3230: u = 163 + 3230*2048 = 6615203, B = 3810357010, arrivals 162/135. -/
theorem cell10_arrivals :
    iter 162 3810357010 = 1 ∧ iter 135 34293213089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3810357010 ↔ P 34293213089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3810357010 ≠ iter k 34293213089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3230: u = 1187 + 3230*4096 = 13231267, B = 7621209874, arrivals 133/87. -/
theorem cell11_arrivals :
    iter 133 7621209874 = 1 ∧ iter 87 68590888865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7621209874 ↔ P 68590888865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 7621209874 = iter 132 68590888865 := by
  decide +kernel
/-- Cell 12 at j = 3230: u = 7331 + 3230*8192 = 26467491, B = 15245274898, arrivals 107/107. -/
theorem cell12_arrivals :
    iter 107 15245274898 = 1 ∧ iter 107 137207474081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15245274898 ↔ P 137207474081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 92, value 38. -/
theorem cell12_meet : iter 92 15245274898 = iter 92 137207474081 := by
  decide +kernel
/-- Cell 13 at j = 3230: u = 3235 + 3230*16384 = 52923555, B = 30483967762, arrivals 192/184. -/
theorem cell13_arrivals :
    iter 192 30483967762 = 1 ∧ iter 184 274355709857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30483967762 ↔ P 274355709857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 30483967762 = iter 191 274355709857 := by
  decide +kernel
/-- Cell 14 at j = 3230: u = 11427 + 3230*32768 = 105852067, B = 60970790674, arrivals 136/277. -/
theorem cell14_arrivals :
    iter 136 60970790674 = 1 ∧ iter 277 548737116065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60970790674 ↔ P 548737116065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60970790674 ≠ iter k 548737116065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3230: u = 27811 + 3230*131072 = 423390371, B = 243872853778, arrivals 195/168. -/
theorem cell16_arrivals :
    iter 195 243872853778 = 1 ∧ iter 168 2194855684001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243872853778 ↔ P 2194855684001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 243872853778 ≠ iter k 2194855684001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3230: u = 224419 + 3230*262144 = 846949539, B = 487842934546, arrivals 112/115. -/
theorem cell17_arrivals :
    iter 112 487842934546 = 1 ∧ iter 115 4390586410913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487842934546 ↔ P 4390586410913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 487842934546 ≠ iter k 4390586410913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3230: u = 93347 + 3230*524288 = 1693543587, B = 975481106194, arrivals 151/178. -/
theorem cell18_arrivals :
    iter 151 975481106194 = 1 ∧ iter 178 8779329955745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975481106194 ↔ P 8779329955745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 975481106194 ≠ iter k 8779329955745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3230: u = 409824419 + 3230*452984832 = 1463550831779, B = 843005279104786, arrivals 267/183. -/
theorem cell28_arrivals :
    iter 267 843005279104786 = 1 ∧ iter 183 7587047511943073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843005279104786 ↔ P 7587047511943073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 843005279104786 = iter 266 7587047511943073 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3230: [0, 3, 4, 7, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3721042 ≠ iter k 33489377 ∧
    iter k 29774098 ≠ iter k 267966881 ∧
    iter k 59546386 ≠ iter k 535917473 ∧
    iter k 476303122 ≠ iter k 4286728097 ∧
    iter k 3810357010 ≠ iter k 34293213089 ∧
    iter k 60970790674 ≠ iter k 548737116065 ∧
    iter k 243872853778 ≠ iter k 2194855684001 ∧
    iter k 487842934546 ≠ iter k 4390586410913 ∧
    iter k 975481106194 ≠ iter k 8779329955745 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3230
