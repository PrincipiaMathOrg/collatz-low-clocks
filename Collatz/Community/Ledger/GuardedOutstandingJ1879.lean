set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1879.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1879, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1879 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1879.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1879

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










/-- Cell 0 at j = 1879: u = 0 + 1879*2 = 3758, B = 2164690, arrivals 132/118. -/
theorem cell0_arrivals :
    iter 132 2164690 = 1 ∧ iter 118 19482209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2164690 ↔ P 19482209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 2164690 = iter 131 19482209 := by
  decide +kernel
/-- Cell 1 at j = 1879: u = 1 + 1879*4 = 7517, B = 4329874, arrivals 138/222. -/
theorem cell1_arrivals :
    iter 138 4329874 = 1 ∧ iter 222 38968865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4329874 ↔ P 38968865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 221, value 2. -/
theorem cell1_meet : iter 221 4329874 = iter 221 38968865 := by
  decide +kernel
/-- Cell 2 at j = 1879: u = 7 + 1879*8 = 15039, B = 8662546, arrivals 134/112. -/
theorem cell2_arrivals :
    iter 134 8662546 = 1 ∧ iter 112 77962913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8662546 ↔ P 77962913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 8662546 = iter 133 77962913 := by
  decide +kernel
/-- Cell 3 at j = 1879: u = 11 + 1879*16 = 30075, B = 17323282, arrivals 140/121. -/
theorem cell3_arrivals :
    iter 140 17323282 = 1 ∧ iter 121 155909537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17323282 ↔ P 155909537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17323282 ≠ iter k 155909537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1879: u = 19 + 1879*32 = 60147, B = 34644754, arrivals 206/133. -/
theorem cell4_arrivals :
    iter 206 34644754 = 1 ∧ iter 133 311802785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34644754 ↔ P 311802785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34644754 ≠ iter k 311802785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1879: u = 3 + 1879*64 = 120259, B = 69269266, arrivals 137/161. -/
theorem cell5_arrivals :
    iter 137 69269266 = 1 ∧ iter 161 623423393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69269266 ↔ P 623423393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 69269266 = iter 160 623423393 := by
  decide +kernel
/-- Cell 6 at j = 1879: u = 99 + 1879*128 = 240611, B = 138592018, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 138592018 = 1 ∧ iter 138 1247328161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138592018 ↔ P 1247328161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 1910. -/
theorem cell6_meet : iter 116 138592018 = iter 116 1247328161 := by
  decide +kernel
/-- Cell 7 at j = 1879: u = 35 + 1879*256 = 481059, B = 277090066, arrivals 247/155. -/
theorem cell7_arrivals :
    iter 247 277090066 = 1 ∧ iter 155 2493810593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277090066 ↔ P 2493810593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 246, value 2. -/
theorem cell7_meet : iter 246 277090066 = iter 246 2493810593 := by
  decide +kernel
/-- Cell 8 at j = 1879: u = 419 + 1879*512 = 962467, B = 554381074, arrivals 91/183. -/
theorem cell8_arrivals :
    iter 91 554381074 = 1 ∧ iter 183 4989429665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554381074 ↔ P 4989429665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 554381074 = iter 182 4989429665 := by
  decide +kernel
/-- Cell 9 at j = 1879: u = 675 + 1879*1024 = 1924771, B = 1108668178, arrivals 138/92. -/
theorem cell9_arrivals :
    iter 138 1108668178 = 1 ∧ iter 92 9978013601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108668178 ↔ P 9978013601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1108668178 = iter 137 9978013601 := by
  decide +kernel
/-- Cell 10 at j = 1879: u = 163 + 1879*2048 = 3848355, B = 2216652562, arrivals 128/128. -/
theorem cell10_arrivals :
    iter 128 2216652562 = 1 ∧ iter 128 19949873057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2216652562 ↔ P 19949873057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 236. -/
theorem cell10_meet : iter 104 2216652562 = iter 104 19949873057 := by
  decide +kernel
/-- Cell 11 at j = 1879: u = 1187 + 1879*4096 = 7697571, B = 4433800978, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4433800978 = 1 ∧ iter 159 39904208801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4433800978 ↔ P 39904208801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 106, value 3179. -/
theorem cell11_meet : iter 106 4433800978 = iter 106 39904208801 := by
  decide +kernel
/-- Cell 12 at j = 1879: u = 7331 + 1879*8192 = 15400099, B = 8870457106, arrivals 144/187. -/
theorem cell12_arrivals :
    iter 144 8870457106 = 1 ∧ iter 187 79834113953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8870457106 ↔ P 79834113953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8870457106 ≠ iter k 79834113953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1879: u = 3235 + 1879*16384 = 30788771, B = 17734332178, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 17734332178 = 1 ∧ iter 177 159608989601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17734332178 ↔ P 159608989601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 125, value 38657. -/
theorem cell13_meet : iter 125 17734332178 = iter 125 159608989601 := by
  decide +kernel
/-- Cell 14 at j = 1879: u = 11427 + 1879*32768 = 61582499, B = 35471519506, arrivals 170/243. -/
theorem cell14_arrivals :
    iter 170 35471519506 = 1 ∧ iter 243 319243675553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35471519506 ↔ P 319243675553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35471519506 ≠ iter k 319243675553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1879: u = 27811 + 1879*131072 = 246312099, B = 141875769106, arrivals 248/148. -/
theorem cell16_arrivals :
    iter 248 141875769106 = 1 ∧ iter 148 1276881921953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141875769106 ↔ P 1276881921953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 247, value 2. -/
theorem cell16_meet : iter 247 141875769106 = iter 247 1276881921953 := by
  decide +kernel
/-- Cell 17 at j = 1879: u = 224419 + 1879*262144 = 492792995, B = 283848765202, arrivals 154/149. -/
theorem cell17_arrivals :
    iter 154 283848765202 = 1 ∧ iter 149 2554638886817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283848765202 ↔ P 2554638886817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 283848765202 ≠ iter k 2554638886817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1879: u = 93347 + 1879*524288 = 985230499, B = 567492767506, arrivals 98/136. -/
theorem cell18_arrivals :
    iter 98 567492767506 = 1 ∧ iter 136 5107434907553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567492767506 ↔ P 5107434907553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 567492767506 = iter 135 5107434907553 := by
  decide +kernel
/-- Cell 28 at j = 1879: u = 409824419 + 1879*452984832 = 851568323747, B = 490503354478354, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 490503354478354 = 1 ∧ iter 190 4414530190305185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490503354478354 ↔ P 4414530190305185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 172832232647. -/
theorem cell28_meet : iter 40 490503354478354 = iter 40 4414530190305185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1879: [3, 4, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17323282 ≠ iter k 155909537 ∧
    iter k 34644754 ≠ iter k 311802785 ∧
    iter k 8870457106 ≠ iter k 79834113953 ∧
    iter k 35471519506 ≠ iter k 319243675553 ∧
    iter k 283848765202 ≠ iter k 2554638886817 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1879
