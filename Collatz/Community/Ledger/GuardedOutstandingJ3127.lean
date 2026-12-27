set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3127.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3127, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3127 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3127.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3127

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










/-- Cell 0 at j = 3127: u = 0 + 3127*2 = 6254, B = 3602386, arrivals 133/68. -/
theorem cell0_arrivals :
    iter 133 3602386 = 1 ∧ iter 68 32421473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3602386 ↔ P 32421473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3602386 ≠ iter k 32421473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3127: u = 1 + 3127*4 = 12509, B = 7205266, arrivals 80/99. -/
theorem cell1_arrivals :
    iter 80 7205266 = 1 ∧ iter 99 64847393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7205266 ↔ P 64847393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7205266 ≠ iter k 64847393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3127: u = 7 + 3127*8 = 25023, B = 14413330, arrivals 154/100. -/
theorem cell2_arrivals :
    iter 154 14413330 = 1 ∧ iter 100 129719969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14413330 ↔ P 129719969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14413330 = iter 153 129719969 := by
  decide +kernel
/-- Cell 3 at j = 3127: u = 11 + 3127*16 = 50043, B = 28824850, arrivals 136/117. -/
theorem cell3_arrivals :
    iter 136 28824850 = 1 ∧ iter 117 259423649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28824850 ↔ P 259423649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28824850 ≠ iter k 259423649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3127: u = 19 + 3127*32 = 100083, B = 57647890, arrivals 156/137. -/
theorem cell4_arrivals :
    iter 156 57647890 = 1 ∧ iter 137 518831009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57647890 ↔ P 518831009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57647890 ≠ iter k 518831009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3127: u = 3 + 3127*64 = 200131, B = 115275538, arrivals 84/176. -/
theorem cell5_arrivals :
    iter 84 115275538 = 1 ∧ iter 176 1037479841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115275538 ↔ P 1037479841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 115275538 = iter 175 1037479841 := by
  decide +kernel
/-- Cell 6 at j = 3127: u = 99 + 3127*128 = 400355, B = 230604562, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 230604562 = 1 ∧ iter 139 2075441057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230604562 ↔ P 2075441057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 15813830. -/
theorem cell6_meet : iter 53 230604562 = iter 53 2075441057 := by
  decide +kernel
/-- Cell 7 at j = 3127: u = 35 + 3127*256 = 800547, B = 461115154, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 461115154 = 1 ∧ iter 178 4150036385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461115154 ↔ P 4150036385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 47. -/
theorem cell7_meet : iter 112 461115154 = iter 112 4150036385 := by
  decide +kernel
/-- Cell 8 at j = 3127: u = 419 + 3127*512 = 1601443, B = 922431250, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 922431250 = 1 ∧ iter 155 8301881249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922431250 ↔ P 8301881249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 29219258. -/
theorem cell8_meet : iter 24 922431250 = iter 24 8301881249 := by
  decide +kernel
/-- Cell 9 at j = 3127: u = 675 + 3127*1024 = 3202723, B = 1844768530, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1844768530 = 1 ∧ iter 180 16602916769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1844768530 ↔ P 16602916769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 19478513. -/
theorem cell9_meet : iter 24 1844768530 = iter 24 16602916769 := by
  decide +kernel
/-- Cell 10 at j = 3127: u = 163 + 3127*2048 = 6404259, B = 3688853266, arrivals 143/143. -/
theorem cell10_arrivals :
    iter 143 3688853266 = 1 ∧ iter 143 33199679393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3688853266 ↔ P 33199679393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 133, value 11. -/
theorem cell10_meet : iter 133 3688853266 = iter 133 33199679393 := by
  decide +kernel
/-- Cell 11 at j = 3127: u = 1187 + 3127*4096 = 12809379, B = 7378202386, arrivals 144/182. -/
theorem cell11_arrivals :
    iter 144 7378202386 = 1 ∧ iter 182 66403821473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7378202386 ↔ P 66403821473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 7378202386 = iter 181 66403821473 := by
  decide +kernel
/-- Cell 12 at j = 3127: u = 7331 + 3127*8192 = 25623715, B = 14759259922, arrivals 145/159. -/
theorem cell12_arrivals :
    iter 145 14759259922 = 1 ∧ iter 159 132833339297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14759259922 ↔ P 132833339297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 14759259922 = iter 158 132833339297 := by
  decide +kernel
/-- Cell 13 at j = 3127: u = 3235 + 3127*16384 = 51236003, B = 29511937810, arrivals 146/287. -/
theorem cell13_arrivals :
    iter 146 29511937810 = 1 ∧ iter 287 265607440289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29511937810 ↔ P 265607440289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29511937810 ≠ iter k 265607440289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3127: u = 11427 + 3127*32768 = 102476963, B = 59026730770, arrivals 212/185. -/
theorem cell14_arrivals :
    iter 212 59026730770 = 1 ∧ iter 185 531240576929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59026730770 ↔ P 531240576929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59026730770 ≠ iter k 531240576929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3127: u = 27811 + 3127*131072 = 409889955, B = 236096614162, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 236096614162 = 1 ∧ iter 149 2124869527457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236096614162 ↔ P 2124869527457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 24985262. -/
theorem cell16_meet : iter 56 236096614162 = iter 56 2124869527457 := by
  decide +kernel
/-- Cell 17 at j = 3127: u = 224419 + 3127*262144 = 819948707, B = 472290455314, arrivals 188/150. -/
theorem cell17_arrivals :
    iter 188 472290455314 = 1 ∧ iter 150 4250614097825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472290455314 ↔ P 4250614097825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 472290455314 = iter 187 4250614097825 := by
  decide +kernel
/-- Cell 18 at j = 3127: u = 93347 + 3127*524288 = 1639541923, B = 944376147730, arrivals 189/170. -/
theorem cell18_arrivals :
    iter 189 944376147730 = 1 ∧ iter 170 8499385329569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944376147730 ↔ P 8499385329569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 944376147730 ≠ iter k 8499385329569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3127: u = 409824419 + 3127*452984832 = 1416893394083, B = 816130594991890, arrivals 278/170. -/
theorem cell28_arrivals :
    iter 278 816130594991890 = 1 ∧ iter 170 7345175354927009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816130594991890 ↔ P 7345175354927009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 816130594991890 = iter 277 7345175354927009 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3127: [0, 1, 3, 4, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3602386 ≠ iter k 32421473 ∧
    iter k 7205266 ≠ iter k 64847393 ∧
    iter k 28824850 ≠ iter k 259423649 ∧
    iter k 57647890 ≠ iter k 518831009 ∧
    iter k 29511937810 ≠ iter k 265607440289 ∧
    iter k 59026730770 ≠ iter k 531240576929 ∧
    iter k 944376147730 ≠ iter k 8499385329569 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3127
