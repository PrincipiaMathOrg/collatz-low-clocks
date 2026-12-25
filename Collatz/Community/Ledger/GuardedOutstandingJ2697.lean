set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2697.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2697, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2697 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2697.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2697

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










/-- Cell 0 at j = 2697: u = 0 + 2697*2 = 5394, B = 3107026, arrivals 101/166. -/
theorem cell0_arrivals :
    iter 101 3107026 = 1 ∧ iter 166 27963233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3107026 ↔ P 27963233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3107026 ≠ iter k 27963233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2697: u = 1 + 2697*4 = 10789, B = 6214546, arrivals 251/167. -/
theorem cell1_arrivals :
    iter 251 6214546 = 1 ∧ iter 167 55930913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6214546 ↔ P 55930913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 250, value 2. -/
theorem cell1_meet : iter 250 6214546 = iter 250 55930913 := by
  decide +kernel
/-- Cell 2 at j = 2697: u = 7 + 2697*8 = 21583, B = 12431890, arrivals 84/176. -/
theorem cell2_arrivals :
    iter 84 12431890 = 1 ∧ iter 176 111887009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12431890 ↔ P 111887009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12431890 = iter 175 111887009 := by
  decide +kernel
/-- Cell 3 at j = 2697: u = 11 + 2697*16 = 43163, B = 24861970, arrivals 196/169. -/
theorem cell3_arrivals :
    iter 196 24861970 = 1 ∧ iter 169 223757729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24861970 ↔ P 223757729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24861970 ≠ iter k 223757729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2697: u = 19 + 2697*32 = 86323, B = 49722130, arrivals 216/170. -/
theorem cell4_arrivals :
    iter 216 49722130 = 1 ∧ iter 170 447499169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49722130 ↔ P 447499169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 215, value 2. -/
theorem cell4_meet : iter 215 49722130 = iter 215 447499169 := by
  decide +kernel
/-- Cell 5 at j = 2697: u = 3 + 2697*64 = 172611, B = 99424018, arrivals 198/179. -/
theorem cell5_arrivals :
    iter 198 99424018 = 1 ∧ iter 179 894816161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99424018 ↔ P 894816161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99424018 ≠ iter k 894816161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2697: u = 99 + 2697*128 = 345315, B = 198901522, arrivals 172/110. -/
theorem cell6_arrivals :
    iter 172 198901522 = 1 ∧ iter 110 1790113697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198901522 ↔ P 1790113697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 198901522 = iter 171 1790113697 := by
  decide +kernel
/-- Cell 7 at j = 2697: u = 35 + 2697*256 = 690467, B = 397709074, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 397709074 = 1 ∧ iter 173 3579381665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397709074 ↔ P 3579381665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 59723723. -/
theorem cell7_meet : iter 17 397709074 = iter 17 3579381665 := by
  decide +kernel
/-- Cell 8 at j = 2697: u = 419 + 2697*512 = 1381283, B = 795619090, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 795619090 = 1 ∧ iter 128 7160571809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795619090 ↔ P 7160571809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 44804108. -/
theorem cell8_meet : iter 20 795619090 = iter 20 7160571809 := by
  decide +kernel
/-- Cell 9 at j = 2697: u = 675 + 2697*1024 = 2762403, B = 1591144210, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 1591144210 = 1 ∧ iter 175 14320297889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1591144210 ↔ P 14320297889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 44801462. -/
theorem cell9_meet : iter 21 1591144210 = iter 21 14320297889 := by
  decide +kernel
/-- Cell 10 at j = 2697: u = 163 + 2697*2048 = 5523619, B = 3181604626, arrivals 222/222. -/
theorem cell10_arrivals :
    iter 222 3181604626 = 1 ∧ iter 222 28634441633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3181604626 ↔ P 28634441633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 5044772. -/
theorem cell10_meet : iter 41 3181604626 = iter 41 28634441633 := by
  decide +kernel
/-- Cell 11 at j = 2697: u = 1187 + 2697*4096 = 11048099, B = 6363705106, arrivals 242/204. -/
theorem cell11_arrivals :
    iter 242 6363705106 = 1 ∧ iter 204 57273345953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6363705106 ↔ P 57273345953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 6363705106 = iter 241 57273345953 := by
  decide +kernel
/-- Cell 12 at j = 2697: u = 7331 + 2697*8192 = 22101155, B = 12730265362, arrivals 116/178. -/
theorem cell12_arrivals :
    iter 116 12730265362 = 1 ∧ iter 178 114572388257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12730265362 ↔ P 114572388257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 12730265362 = iter 177 114572388257 := by
  decide +kernel
/-- Cell 13 at j = 2697: u = 3235 + 2697*16384 = 44190883, B = 25453948690, arrivals 187/133. -/
theorem cell13_arrivals :
    iter 187 25453948690 = 1 ∧ iter 133 229085538209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25453948690 ↔ P 229085538209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 25453948690 = iter 186 229085538209 := by
  decide +kernel
/-- Cell 14 at j = 2697: u = 11427 + 2697*32768 = 88386723, B = 50910752530, arrivals 150/153. -/
theorem cell14_arrivals :
    iter 150 50910752530 = 1 ∧ iter 153 458196772769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50910752530 ↔ P 458196772769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50910752530 ≠ iter k 458196772769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2697: u = 27811 + 2697*131072 = 353528995, B = 203632701202, arrivals 247/247. -/
theorem cell16_arrivals :
    iter 247 203632701202 = 1 ∧ iter 247 1832694310817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203632701202 ↔ P 1832694310817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2225. -/
theorem cell16_meet : iter 158 203632701202 = iter 158 1832694310817 := by
  decide +kernel
/-- Cell 17 at j = 2697: u = 224419 + 2697*262144 = 707226787, B = 407362629394, arrivals 137/137. -/
theorem cell17_arrivals :
    iter 137 407362629394 = 1 ∧ iter 137 3666263664545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407362629394 ↔ P 3666263664545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 39962. -/
theorem cell17_meet : iter 74 407362629394 = iter 74 3666263664545 := by
  decide +kernel
/-- Cell 18 at j = 2697: u = 93347 + 2697*524288 = 1414098083, B = 814520495890, arrivals 184/230. -/
theorem cell18_arrivals :
    iter 184 814520495890 = 1 ∧ iter 230 7330684463009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814520495890 ↔ P 7330684463009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 814520495890 = iter 229 7330684463009 := by
  decide +kernel
/-- Cell 28 at j = 2697: u = 409824419 + 2697*452984832 = 1222109916323, B = 703935311802130, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 703935311802130 = 1 ∧ iter 235 6335417806219169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703935311802130 ↔ P 6335417806219169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 330715268894. -/
theorem cell28_meet : iter 38 703935311802130 = iter 38 6335417806219169 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2697: [0, 3, 5, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3107026 ≠ iter k 27963233 ∧
    iter k 24861970 ≠ iter k 223757729 ∧
    iter k 99424018 ≠ iter k 894816161 ∧
    iter k 50910752530 ≠ iter k 458196772769 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2697
