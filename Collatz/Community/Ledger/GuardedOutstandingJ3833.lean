set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3833.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3833, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3833 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3833.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3833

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










/-- Cell 0 at j = 3833: u = 0 + 3833*2 = 7666, B = 4415698, arrivals 138/111. -/
theorem cell0_arrivals :
    iter 138 4415698 = 1 ∧ iter 111 39741281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4415698 ↔ P 39741281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4415698 ≠ iter k 39741281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3833: u = 1 + 3833*4 = 15333, B = 8831890, arrivals 66/120. -/
theorem cell1_arrivals :
    iter 66 8831890 = 1 ∧ iter 120 79487009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8831890 ↔ P 79487009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8831890 = iter 119 79487009 := by
  decide +kernel
/-- Cell 2 at j = 3833: u = 7 + 3833*8 = 30671, B = 17666578, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 17666578 = 1 ∧ iter 102 158999201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17666578 ↔ P 158999201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 101. -/
theorem cell2_meet : iter 84 17666578 = iter 84 158999201 := by
  decide +kernel
/-- Cell 3 at j = 3833: u = 11 + 3833*16 = 61339, B = 35331346, arrivals 187/103. -/
theorem cell3_arrivals :
    iter 187 35331346 = 1 ∧ iter 103 317982113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35331346 ↔ P 317982113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 35331346 = iter 186 317982113 := by
  decide +kernel
/-- Cell 4 at j = 3833: u = 19 + 3833*32 = 122675, B = 70660882, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 70660882 = 1 ∧ iter 142 635947937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70660882 ↔ P 635947937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 70660882 = iter 141 635947937 := by
  decide +kernel
/-- Cell 5 at j = 3833: u = 3 + 3833*64 = 245315, B = 141301522, arrivals 132/162. -/
theorem cell5_arrivals :
    iter 132 141301522 = 1 ∧ iter 162 1271713697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141301522 ↔ P 1271713697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 141301522 = iter 161 1271713697 := by
  decide +kernel
/-- Cell 6 at j = 3833: u = 99 + 3833*128 = 490723, B = 282656530, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 282656530 = 1 ∧ iter 106 2543908769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282656530 ↔ P 2543908769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 31834766. -/
theorem cell6_meet : iter 19 282656530 = iter 19 2543908769 := by
  decide +kernel
/-- Cell 7 at j = 3833: u = 35 + 3833*256 = 981283, B = 565219090, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 565219090 = 1 ∧ iter 164 5086971809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565219090 ↔ P 5086971809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 84878597. -/
theorem cell7_meet : iter 17 565219090 = iter 17 5086971809 := by
  decide +kernel
/-- Cell 8 at j = 3833: u = 419 + 3833*512 = 1962915, B = 1130639122, arrivals 108/135. -/
theorem cell8_arrivals :
    iter 108 1130639122 = 1 ∧ iter 135 10175752097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130639122 ↔ P 10175752097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1130639122 ≠ iter k 10175752097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3833: u = 675 + 3833*1024 = 3925667, B = 2261184274, arrivals 136/258. -/
theorem cell9_arrivals :
    iter 136 2261184274 = 1 ∧ iter 258 20350658465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2261184274 ↔ P 20350658465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 257, value 2. -/
theorem cell9_meet : iter 257 2261184274 = iter 257 20350658465 := by
  decide +kernel
/-- Cell 10 at j = 3833: u = 163 + 3833*2048 = 7850147, B = 4521684754, arrivals 194/194. -/
theorem cell10_arrivals :
    iter 194 4521684754 = 1 ∧ iter 194 40695162785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4521684754 ↔ P 40695162785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 32, value 15106340. -/
theorem cell10_meet : iter 32 4521684754 = iter 32 40695162785 := by
  decide +kernel
/-- Cell 11 at j = 3833: u = 1187 + 3833*4096 = 15701155, B = 9043865362, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9043865362 = 1 ∧ iter 195 81394788257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9043865362 ↔ P 81394788257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 143238332. -/
theorem cell11_meet : iter 25 9043865362 = iter 25 81394788257 := by
  decide +kernel
/-- Cell 12 at j = 3833: u = 7331 + 3833*8192 = 31407267, B = 18090585874, arrivals 139/383. -/
theorem cell12_arrivals :
    iter 139 18090585874 = 1 ∧ iter 383 162815272865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18090585874 ↔ P 162815272865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 382, value 2. -/
theorem cell12_meet : iter 382 18090585874 = iter 382 162815272865 := by
  decide +kernel
/-- Cell 13 at j = 3833: u = 3235 + 3833*16384 = 62803107, B = 36174589714, arrivals 170/273. -/
theorem cell13_arrivals :
    iter 170 36174589714 = 1 ∧ iter 273 325571307425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36174589714 ↔ P 325571307425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36174589714 ≠ iter k 325571307425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3833: u = 11427 + 3833*32768 = 125611171, B = 72352034578, arrivals 263/198. -/
theorem cell14_arrivals :
    iter 263 72352034578 = 1 ∧ iter 198 651168311201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72352034578 ↔ P 651168311201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72352034578 ≠ iter k 651168311201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3833: u = 27811 + 3833*131072 = 502426787, B = 289397829394, arrivals 173/200. -/
theorem cell16_arrivals :
    iter 173 289397829394 = 1 ∧ iter 200 2604580464545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289397829394 ↔ P 2604580464545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 289397829394 ≠ iter k 2604580464545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3833: u = 224419 + 3833*262144 = 1005022371, B = 578892885778, arrivals 196/117. -/
theorem cell17_arrivals :
    iter 196 578892885778 = 1 ∧ iter 117 5210035972001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578892885778 ↔ P 5210035972001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 578892885778 ≠ iter k 5210035972001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3833: u = 93347 + 3833*524288 = 2009689251, B = 1157581008658, arrivals 202/197. -/
theorem cell18_arrivals :
    iter 202 1157581008658 = 1 ∧ iter 197 10418229077921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157581008658 ↔ P 10418229077921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1157581008658 ≠ iter k 10418229077921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3833: u = 409824419 + 3833*452984832 = 1736700685475, B = 1000339594833682, arrivals 207/188. -/
theorem cell28_arrivals :
    iter 207 1000339594833682 = 1 ∧ iter 188 9003056353503137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000339594833682 ↔ P 9003056353503137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1000339594833682 ≠ iter k 9003056353503137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3833: [0, 8, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4415698 ≠ iter k 39741281 ∧
    iter k 1130639122 ≠ iter k 10175752097 ∧
    iter k 36174589714 ≠ iter k 325571307425 ∧
    iter k 72352034578 ≠ iter k 651168311201 ∧
    iter k 289397829394 ≠ iter k 2604580464545 ∧
    iter k 578892885778 ≠ iter k 5210035972001 ∧
    iter k 1157581008658 ≠ iter k 10418229077921 ∧
    iter k 1000339594833682 ≠ iter k 9003056353503137 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3833
