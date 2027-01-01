set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3112.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3112, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3112 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3112.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3112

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










/-- Cell 0 at j = 3112: u = 0 + 3112*2 = 6224, B = 3585106, arrivals 152/125. -/
theorem cell0_arrivals :
    iter 152 3585106 = 1 ∧ iter 125 32265953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3585106 ↔ P 32265953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3585106 ≠ iter k 32265953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3112: u = 1 + 3112*4 = 12449, B = 7170706, arrivals 69/126. -/
theorem cell1_arrivals :
    iter 69 7170706 = 1 ∧ iter 126 64536353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7170706 ↔ P 64536353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7170706 ≠ iter k 64536353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3112: u = 7 + 3112*8 = 24903, B = 14344210, arrivals 135/97. -/
theorem cell2_arrivals :
    iter 135 14344210 = 1 ∧ iter 97 129097889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14344210 ↔ P 129097889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14344210 = iter 134 129097889 := by
  decide +kernel
/-- Cell 3 at j = 3112: u = 11 + 3112*16 = 49803, B = 28686610, arrivals 155/128. -/
theorem cell3_arrivals :
    iter 155 28686610 = 1 ∧ iter 128 258179489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28686610 ↔ P 258179489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28686610 ≠ iter k 258179489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3112: u = 19 + 3112*32 = 99603, B = 57371410, arrivals 99/175. -/
theorem cell4_arrivals :
    iter 99 57371410 = 1 ∧ iter 175 516342689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57371410 ↔ P 516342689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 57371410 = iter 174 516342689 := by
  decide +kernel
/-- Cell 5 at j = 3112: u = 3 + 3112*64 = 199171, B = 114722578, arrivals 279/130. -/
theorem cell5_arrivals :
    iter 279 114722578 = 1 ∧ iter 130 1032503201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114722578 ↔ P 1032503201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114722578 ≠ iter k 1032503201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3112: u = 99 + 3112*128 = 398435, B = 229498642, arrivals 120/158. -/
theorem cell6_arrivals :
    iter 120 229498642 = 1 ∧ iter 158 2065487777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229498642 ↔ P 2065487777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 229498642 = iter 157 2065487777 := by
  decide +kernel
/-- Cell 7 at j = 3112: u = 35 + 3112*256 = 796707, B = 458903314, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 458903314 = 1 ∧ iter 178 4130129825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458903314 ↔ P 4130129825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45942149. -/
theorem cell7_meet : iter 16 458903314 = iter 16 4130129825 := by
  decide +kernel
/-- Cell 8 at j = 3112: u = 419 + 3112*512 = 1593763, B = 918007570, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 918007570 = 1 ∧ iter 95 8262068129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918007570 ↔ P 8262068129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 68928311. -/
theorem cell8_meet : iter 18 918007570 = iter 18 8262068129 := by
  decide +kernel
/-- Cell 9 at j = 3112: u = 675 + 3112*1024 = 3187363, B = 1835921170, arrivals 245/180. -/
theorem cell9_arrivals :
    iter 245 1835921170 = 1 ∧ iter 180 16523290529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1835921170 ↔ P 16523290529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1835921170 ≠ iter k 16523290529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3112: u = 163 + 3112*2048 = 6373539, B = 3671158546, arrivals 162/143. -/
theorem cell10_arrivals :
    iter 162 3671158546 = 1 ∧ iter 143 33040426913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3671158546 ↔ P 33040426913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3671158546 ≠ iter k 33040426913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3112: u = 1187 + 3112*4096 = 12747939, B = 7342812946, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 7342812946 = 1 ∧ iter 136 66085316513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7342812946 ↔ P 66085316513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 184403. -/
theorem cell11_meet : iter 66 7342812946 = iter 66 66085316513 := by
  decide +kernel
/-- Cell 12 at j = 3112: u = 7331 + 3112*8192 = 25500835, B = 14688481042, arrivals 107/243. -/
theorem cell12_arrivals :
    iter 107 14688481042 = 1 ∧ iter 243 132196329377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14688481042 ↔ P 132196329377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 14688481042 = iter 242 132196329377 := by
  decide +kernel
/-- Cell 13 at j = 3112: u = 3235 + 3112*16384 = 50990243, B = 29370380050, arrivals 184/222. -/
theorem cell13_arrivals :
    iter 184 29370380050 = 1 ∧ iter 222 264333420449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29370380050 ↔ P 264333420449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 29370380050 = iter 221 264333420449 := by
  decide +kernel
/-- Cell 14 at j = 3112: u = 11427 + 3112*32768 = 101985443, B = 58743615250, arrivals 139/223. -/
theorem cell14_arrivals :
    iter 139 58743615250 = 1 ∧ iter 223 528692537249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58743615250 ↔ P 528692537249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 58743615250 = iter 222 528692537249 := by
  decide +kernel
/-- Cell 16 at j = 3112: u = 27811 + 3112*131072 = 407923875, B = 234964152082, arrivals 141/247. -/
theorem cell16_arrivals :
    iter 141 234964152082 = 1 ∧ iter 247 2114677368737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234964152082 ↔ P 2114677368737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 234964152082 = iter 246 2114677368737 := by
  decide +kernel
/-- Cell 17 at j = 3112: u = 224419 + 3112*262144 = 816016547, B = 470025531154, arrivals 253/131. -/
theorem cell17_arrivals :
    iter 253 470025531154 = 1 ∧ iter 131 4230229780385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470025531154 ↔ P 4230229780385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 470025531154 = iter 252 4230229780385 := by
  decide +kernel
/-- Cell 18 at j = 3112: u = 93347 + 3112*524288 = 1631677603, B = 939846299410, arrivals 170/249. -/
theorem cell18_arrivals :
    iter 170 939846299410 = 1 ∧ iter 249 8458616694689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939846299410 ↔ P 8458616694689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 939846299410 ≠ iter k 8458616694689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3112: u = 409824419 + 3112*452984832 = 1410098621603, B = 812216806043410, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 812216806043410 = 1 ∧ iter 259 7309951254390689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812216806043410 ↔ P 7309951254390689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 381586908494. -/
theorem cell28_meet : iter 38 812216806043410 = iter 38 7309951254390689 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3112: [0, 1, 3, 5, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3585106 ≠ iter k 32265953 ∧
    iter k 7170706 ≠ iter k 64536353 ∧
    iter k 28686610 ≠ iter k 258179489 ∧
    iter k 114722578 ≠ iter k 1032503201 ∧
    iter k 1835921170 ≠ iter k 16523290529 ∧
    iter k 3671158546 ≠ iter k 33040426913 ∧
    iter k 939846299410 ≠ iter k 8458616694689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3112
