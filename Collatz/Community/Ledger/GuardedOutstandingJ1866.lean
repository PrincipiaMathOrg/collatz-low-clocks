set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1866.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1866, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1866 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1866.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1866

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










/-- Cell 0 at j = 1866: u = 0 + 1866*2 = 3732, B = 2149714, arrivals 137/194. -/
theorem cell0_arrivals :
    iter 137 2149714 = 1 ∧ iter 194 19347425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2149714 ↔ P 19347425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2149714 ≠ iter k 19347425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1866: u = 1 + 1866*4 = 7465, B = 4299922, arrivals 130/157. -/
theorem cell1_arrivals :
    iter 130 4299922 = 1 ∧ iter 157 38699297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4299922 ↔ P 38699297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4299922 ≠ iter k 38699297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1866: u = 7 + 1866*8 = 14935, B = 8602642, arrivals 112/131. -/
theorem cell2_arrivals :
    iter 112 8602642 = 1 ∧ iter 131 77423777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8602642 ↔ P 77423777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8602642 ≠ iter k 77423777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1866: u = 11 + 1866*16 = 29867, B = 17203474, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 17203474 = 1 ∧ iter 94 154831265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17203474 ↔ P 154831265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 821. -/
theorem cell3_meet : iter 73 17203474 = iter 73 154831265 := by
  decide +kernel
/-- Cell 4 at j = 1866: u = 19 + 1866*32 = 59731, B = 34405138, arrivals 114/141. -/
theorem cell4_arrivals :
    iter 114 34405138 = 1 ∧ iter 141 309646241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34405138 ↔ P 309646241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34405138 ≠ iter k 309646241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1866: u = 3 + 1866*64 = 119427, B = 68790034, arrivals 161/104. -/
theorem cell5_arrivals :
    iter 161 68790034 = 1 ∧ iter 104 619110305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68790034 ↔ P 619110305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68790034 ≠ iter k 619110305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1866: u = 99 + 1866*128 = 238947, B = 137633554, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 137633554 = 1 ∧ iter 97 1238701985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137633554 ↔ P 1238701985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 919631. -/
theorem cell6_meet : iter 31 137633554 = iter 31 1238701985 := by
  decide +kernel
/-- Cell 7 at j = 1866: u = 35 + 1866*256 = 477731, B = 275173138, arrivals 171/136. -/
theorem cell7_arrivals :
    iter 171 275173138 = 1 ∧ iter 136 2476558241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275173138 ↔ P 2476558241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 275173138 ≠ iter k 2476558241 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1866: u = 419 + 1866*512 = 955811, B = 550547218, arrivals 202/137. -/
theorem cell8_arrivals :
    iter 202 550547218 = 1 ∧ iter 137 4954924961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550547218 ↔ P 4954924961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 550547218 ≠ iter k 4954924961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1866: u = 675 + 1866*1024 = 1911459, B = 1101000466, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1101000466 = 1 ∧ iter 100 9909004193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101000466 ↔ P 9909004193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 1963973. -/
theorem cell9_meet : iter 44 1101000466 = iter 44 9909004193 := by
  decide +kernel
/-- Cell 10 at j = 1866: u = 163 + 1866*2048 = 3821731, B = 2201317138, arrivals 93/231. -/
theorem cell10_arrivals :
    iter 93 2201317138 = 1 ∧ iter 231 19811854241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2201317138 ↔ P 19811854241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 2201317138 = iter 230 19811854241 := by
  decide +kernel
/-- Cell 11 at j = 1866: u = 1187 + 1866*4096 = 7644323, B = 4403130130, arrivals 140/205. -/
theorem cell11_arrivals :
    iter 140 4403130130 = 1 ∧ iter 205 39628171169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4403130130 ↔ P 39628171169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4403130130 ≠ iter k 39628171169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1866: u = 7331 + 1866*8192 = 15293603, B = 8809115410, arrivals 149/149. -/
theorem cell12_arrivals :
    iter 149 8809115410 = 1 ∧ iter 149 79282038689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8809115410 ↔ P 79282038689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 80, value 29531. -/
theorem cell12_meet : iter 80 8809115410 = iter 80 79282038689 := by
  decide +kernel
/-- Cell 13 at j = 1866: u = 3235 + 1866*16384 = 30575779, B = 17611648786, arrivals 150/169. -/
theorem cell13_arrivals :
    iter 150 17611648786 = 1 ∧ iter 169 158504839073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17611648786 ↔ P 158504839073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17611648786 ≠ iter k 158504839073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1866: u = 11427 + 1866*32768 = 61156515, B = 35226152722, arrivals 189/189. -/
theorem cell14_arrivals :
    iter 189 35226152722 = 1 ∧ iter 189 317035374497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35226152722 ↔ P 317035374497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 167564396. -/
theorem cell14_meet : iter 41 35226152722 = iter 41 317035374497 := by
  decide +kernel
/-- Cell 16 at j = 1866: u = 27811 + 1866*131072 = 244608163, B = 140894301970, arrivals 172/180. -/
theorem cell16_arrivals :
    iter 172 140894301970 = 1 ∧ iter 180 1268048717729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140894301970 ↔ P 1268048717729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 140894301970 = iter 179 1268048717729 := by
  decide +kernel
/-- Cell 17 at j = 1866: u = 224419 + 1866*262144 = 489385123, B = 281885830930, arrivals 211/173. -/
theorem cell17_arrivals :
    iter 211 281885830930 = 1 ∧ iter 173 2536972478369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281885830930 ↔ P 2536972478369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 281885830930 = iter 210 2536972478369 := by
  decide +kernel
/-- Cell 18 at j = 1866: u = 93347 + 1866*524288 = 978414755, B = 563566898962, arrivals 250/182. -/
theorem cell18_arrivals :
    iter 250 563566898962 = 1 ∧ iter 182 5072102090657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563566898962 ↔ P 5072102090657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 249, value 2. -/
theorem cell18_meet : iter 249 563566898962 = iter 249 5072102090657 := by
  decide +kernel
/-- Cell 28 at j = 1866: u = 409824419 + 1866*452984832 = 845679520931, B = 487111404056338, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 487111404056338 = 1 ∧ iter 225 4384002636507041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487111404056338 ↔ P 4384002636507041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 145309889. -/
theorem cell28_meet : iter 93 487111404056338 = iter 93 4384002636507041 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1866: [0, 1, 2, 4, 5, 7, 8, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2149714 ≠ iter k 19347425 ∧
    iter k 4299922 ≠ iter k 38699297 ∧
    iter k 8602642 ≠ iter k 77423777 ∧
    iter k 34405138 ≠ iter k 309646241 ∧
    iter k 68790034 ≠ iter k 619110305 ∧
    iter k 275173138 ≠ iter k 2476558241 ∧
    iter k 550547218 ≠ iter k 4954924961 ∧
    iter k 4403130130 ≠ iter k 39628171169 ∧
    iter k 17611648786 ≠ iter k 158504839073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1866
