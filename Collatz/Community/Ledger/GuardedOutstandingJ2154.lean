set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2154.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2154, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2154 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2154.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2154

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










/-- Cell 0 at j = 2154: u = 0 + 2154*2 = 4308, B = 2481490, arrivals 99/107. -/
theorem cell0_arrivals :
    iter 99 2481490 = 1 ∧ iter 107 22333409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2481490 ↔ P 22333409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2481490 = iter 106 22333409 := by
  decide +kernel
/-- Cell 1 at j = 2154: u = 1 + 2154*4 = 8617, B = 4963474, arrivals 173/97. -/
theorem cell1_arrivals :
    iter 173 4963474 = 1 ∧ iter 97 44671265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4963474 ↔ P 44671265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 4963474 = iter 172 44671265 := by
  decide +kernel
/-- Cell 2 at j = 2154: u = 7 + 2154*8 = 17239, B = 9929746, arrivals 117/163. -/
theorem cell2_arrivals :
    iter 117 9929746 = 1 ∧ iter 163 89367713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9929746 ↔ P 89367713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 9929746 = iter 162 89367713 := by
  decide +kernel
/-- Cell 3 at j = 2154: u = 11 + 2154*16 = 34475, B = 19857682, arrivals 164/126. -/
theorem cell3_arrivals :
    iter 164 19857682 = 1 ∧ iter 126 178719137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19857682 ↔ P 178719137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 19857682 = iter 163 178719137 := by
  decide +kernel
/-- Cell 4 at j = 2154: u = 19 + 2154*32 = 68947, B = 39713554, arrivals 62/100. -/
theorem cell4_arrivals :
    iter 62 39713554 = 1 ∧ iter 100 357421985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39713554 ↔ P 357421985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 39713554 = iter 99 357421985 := by
  decide +kernel
/-- Cell 5 at j = 2154: u = 3 + 2154*64 = 137859, B = 79406866, arrivals 120/101. -/
theorem cell5_arrivals :
    iter 120 79406866 = 1 ∧ iter 101 714661793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79406866 ↔ P 714661793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79406866 ≠ iter k 714661793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2154: u = 99 + 2154*128 = 275811, B = 158867218, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 158867218 = 1 ∧ iter 102 1429804961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158867218 ↔ P 1429804961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 45291008. -/
theorem cell6_meet : iter 24 158867218 = iter 24 1429804961 := by
  decide +kernel
/-- Cell 7 at j = 2154: u = 35 + 2154*256 = 551459, B = 317640466, arrivals 271/68. -/
theorem cell7_arrivals :
    iter 271 317640466 = 1 ∧ iter 68 2858764193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317640466 ↔ P 2858764193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 317640466 ≠ iter k 2858764193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2154: u = 419 + 2154*512 = 1103267, B = 635481874, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 635481874 = 1 ∧ iter 169 5719336865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635481874 ↔ P 5719336865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 161037983. -/
theorem cell8_meet : iter 21 635481874 = iter 21 5719336865 := by
  decide +kernel
/-- Cell 9 at j = 2154: u = 675 + 2154*1024 = 2206371, B = 1270869778, arrivals 132/170. -/
theorem cell9_arrivals :
    iter 132 1270869778 = 1 ∧ iter 170 11437828001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1270869778 ↔ P 11437828001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1270869778 = iter 169 11437828001 := by
  decide +kernel
/-- Cell 10 at j = 2154: u = 163 + 2154*2048 = 4411555, B = 2541055762, arrivals 171/171. -/
theorem cell10_arrivals :
    iter 171 2541055762 = 1 ∧ iter 171 22869501857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2541055762 ↔ P 22869501857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 14375. -/
theorem cell10_meet : iter 84 2541055762 = iter 84 22869501857 := by
  decide +kernel
/-- Cell 11 at j = 2154: u = 1187 + 2154*4096 = 8823971, B = 5082607378, arrivals 183/248. -/
theorem cell11_arrivals :
    iter 183 5082607378 = 1 ∧ iter 248 45743466401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5082607378 ↔ P 45743466401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5082607378 ≠ iter k 45743466401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2154: u = 7331 + 2154*8192 = 17652899, B = 10168069906, arrivals 173/111. -/
theorem cell12_arrivals :
    iter 173 10168069906 = 1 ∧ iter 111 91512629153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10168069906 ↔ P 91512629153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 10168069906 = iter 172 91512629153 := by
  decide +kernel
/-- Cell 13 at j = 2154: u = 3235 + 2154*16384 = 35294371, B = 20329557778, arrivals 174/250. -/
theorem cell13_arrivals :
    iter 174 20329557778 = 1 ∧ iter 250 182966020001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20329557778 ↔ P 182966020001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 20329557778 = iter 249 182966020001 := by
  decide +kernel
/-- Cell 14 at j = 2154: u = 11427 + 2154*32768 = 70593699, B = 40661970706, arrivals 175/251. -/
theorem cell14_arrivals :
    iter 175 40661970706 = 1 ∧ iter 251 365957736353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40661970706 ↔ P 365957736353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 250, value 2. -/
theorem cell14_meet : iter 250 40661970706 = iter 250 365957736353 := by
  decide +kernel
/-- Cell 16 at j = 2154: u = 27811 + 2154*131072 = 282356899, B = 162637573906, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 162637573906 = 1 ∧ iter 169 1463738165153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162637573906 ↔ P 1463738165153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 50939084. -/
theorem cell16_meet : iter 37 162637573906 = iter 37 1463738165153 := by
  decide +kernel
/-- Cell 17 at j = 2154: u = 224419 + 2154*262144 = 564882595, B = 325372374802, arrivals 132/140. -/
theorem cell17_arrivals :
    iter 132 325372374802 = 1 ∧ iter 140 2928351373217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325372374802 ↔ P 2928351373217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 325372374802 = iter 139 2928351373217 := by
  decide +kernel
/-- Cell 18 at j = 2154: u = 93347 + 2154*524288 = 1129409699, B = 650539986706, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 650539986706 = 1 ∧ iter 190 5854859880353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650539986706 ↔ P 5854859880353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 1460. -/
theorem cell18_meet : iter 127 650539986706 = iter 127 5854859880353 := by
  decide +kernel
/-- Cell 28 at j = 2154: u = 409824419 + 2154*452984832 = 976139152547, B = 562256151867154, arrivals 214/203. -/
theorem cell28_arrivals :
    iter 214 562256151867154 = 1 ∧ iter 203 5060305366804385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562256151867154 ↔ P 5060305366804385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 562256151867154 ≠ iter k 5060305366804385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2154: [5, 7, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 79406866 ≠ iter k 714661793 ∧
    iter k 317640466 ≠ iter k 2858764193 ∧
    iter k 5082607378 ≠ iter k 45743466401 ∧
    iter k 562256151867154 ≠ iter k 5060305366804385 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2154
