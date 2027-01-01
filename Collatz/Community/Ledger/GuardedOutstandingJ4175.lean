set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4175.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4175, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4175 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4175.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4175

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










/-- Cell 0 at j = 4175: u = 0 + 4175*2 = 8350, B = 4809682, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4809682 = 1 ∧ iter 81 43287137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4809682 ↔ P 43287137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 43436. -/
theorem cell0_meet : iter 48 4809682 = iter 48 43287137 := by
  decide +kernel
/-- Cell 1 at j = 4175: u = 1 + 4175*4 = 16701, B = 9619858, arrivals 98/55. -/
theorem cell1_arrivals :
    iter 98 9619858 = 1 ∧ iter 55 86578721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9619858 ↔ P 86578721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9619858 ≠ iter k 86578721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4175: u = 7 + 4175*8 = 33407, B = 19242514, arrivals 67/167. -/
theorem cell2_arrivals :
    iter 67 19242514 = 1 ∧ iter 167 173182625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19242514 ↔ P 173182625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 19242514 = iter 166 173182625 := by
  decide +kernel
/-- Cell 3 at j = 4175: u = 11 + 4175*16 = 66811, B = 38483218, arrivals 157/84. -/
theorem cell3_arrivals :
    iter 157 38483218 = 1 ∧ iter 84 346348961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38483218 ↔ P 346348961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38483218 ≠ iter k 346348961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4175: u = 19 + 4175*32 = 133619, B = 76964626, arrivals 101/150. -/
theorem cell4_arrivals :
    iter 101 76964626 = 1 ∧ iter 150 692681633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76964626 ↔ P 692681633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76964626 ≠ iter k 692681633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4175: u = 3 + 4175*64 = 267203, B = 153909010, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 153909010 = 1 ∧ iter 178 1385181089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153909010 ↔ P 1385181089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 35141627. -/
theorem cell5_meet : iter 37 153909010 = iter 37 1385181089 := by
  decide +kernel
/-- Cell 6 at j = 4175: u = 99 + 4175*128 = 534499, B = 307871506, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 307871506 = 1 ∧ iter 103 2770843553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307871506 ↔ P 2770843553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 578564. -/
theorem cell6_meet : iter 36 307871506 = iter 36 2770843553 := by
  decide +kernel
/-- Cell 7 at j = 4175: u = 35 + 4175*256 = 1068835, B = 615649042, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 615649042 = 1 ∧ iter 199 5540841377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615649042 ↔ P 5540841377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 138677447. -/
theorem cell7_meet : iter 18 615649042 = iter 18 5540841377 := by
  decide +kernel
/-- Cell 8 at j = 4175: u = 419 + 4175*512 = 2138019, B = 1231499026, arrivals 227/200. -/
theorem cell8_arrivals :
    iter 227 1231499026 = 1 ∧ iter 200 11083491233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231499026 ↔ P 11083491233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1231499026 ≠ iter k 11083491233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4175: u = 675 + 4175*1024 = 4275875, B = 2462904082, arrivals 201/155. -/
theorem cell9_arrivals :
    iter 201 2462904082 = 1 ∧ iter 155 22166136737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2462904082 ↔ P 22166136737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2462904082 = iter 200 22166136737 := by
  decide +kernel
/-- Cell 10 at j = 4175: u = 163 + 4175*2048 = 8550563, B = 4925124370, arrivals 64/99. -/
theorem cell10_arrivals :
    iter 64 4925124370 = 1 ∧ iter 99 44326119329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4925124370 ↔ P 44326119329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4925124370 ≠ iter k 44326119329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4175: u = 1187 + 4175*4096 = 17101987, B = 9850744594, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 9850744594 = 1 ∧ iter 203 88656701345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9850744594 ↔ P 88656701345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 238025. -/
theorem cell11_meet : iter 93 9850744594 = iter 93 88656701345 := by
  decide +kernel
/-- Cell 12 at j = 4175: u = 7331 + 4175*8192 = 34208931, B = 19704344338, arrivals 204/269. -/
theorem cell12_arrivals :
    iter 204 19704344338 = 1 ∧ iter 269 177339099041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19704344338 ↔ P 177339099041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19704344338 ≠ iter k 177339099041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4175: u = 3235 + 4175*16384 = 68406435, B = 39402106642, arrivals 251/186. -/
theorem cell13_arrivals :
    iter 251 39402106642 = 1 ∧ iter 186 354618959777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39402106642 ↔ P 354618959777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39402106642 ≠ iter k 354618959777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4175: u = 11427 + 4175*32768 = 136817827, B = 78807068434, arrivals 206/133. -/
theorem cell14_arrivals :
    iter 206 78807068434 = 1 ∧ iter 133 709263615905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78807068434 ↔ P 709263615905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78807068434 ≠ iter k 709263615905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4175: u = 27811 + 4175*131072 = 547253411, B = 315217964818, arrivals 135/208. -/
theorem cell16_arrivals :
    iter 135 315217964818 = 1 ∧ iter 208 2836961683361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315217964818 ↔ P 2836961683361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 315217964818 ≠ iter k 2836961683361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4175: u = 224419 + 4175*262144 = 1094675619, B = 630533156626, arrivals 152/266. -/
theorem cell17_arrivals :
    iter 152 630533156626 = 1 ∧ iter 266 5674798409633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630533156626 ↔ P 5674798409633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 630533156626 = iter 265 5674798409633 := by
  decide +kernel
/-- Cell 18 at j = 4175: u = 93347 + 4175*524288 = 2188995747, B = 1260861550354, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 1260861550354 = 1 ∧ iter 118 11347753953185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260861550354 ↔ P 11347753953185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 1601189633. -/
theorem cell18_meet : iter 54 1260861550354 = iter 54 11347753953185 := by
  decide +kernel
/-- Cell 28 at j = 4175: u = 409824419 + 4175*452984832 = 1891621498019, B = 1089573982859026, arrivals 188/299. -/
theorem cell28_arrivals :
    iter 188 1089573982859026 = 1 ∧ iter 299 9806165845731233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089573982859026 ↔ P 9806165845731233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1089573982859026 ≠ iter k 9806165845731233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4175: [1, 3, 4, 8, 10, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9619858 ≠ iter k 86578721 ∧
    iter k 38483218 ≠ iter k 346348961 ∧
    iter k 76964626 ≠ iter k 692681633 ∧
    iter k 1231499026 ≠ iter k 11083491233 ∧
    iter k 4925124370 ≠ iter k 44326119329 ∧
    iter k 19704344338 ≠ iter k 177339099041 ∧
    iter k 39402106642 ≠ iter k 354618959777 ∧
    iter k 78807068434 ≠ iter k 709263615905 ∧
    iter k 315217964818 ≠ iter k 2836961683361 ∧
    iter k 1089573982859026 ≠ iter k 9806165845731233 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4175
