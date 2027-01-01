set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 357.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 357, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 357 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 357.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ357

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










/-- Cell 0 at j = 357: u = 0 + 357*2 = 714, B = 411346, arrivals 95/60. -/
theorem cell0_arrivals :
    iter 95 411346 = 1 ∧ iter 60 3702113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411346 ↔ P 3702113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 411346 ≠ iter k 3702113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 357: u = 1 + 357*4 = 1429, B = 823186, arrivals 115/61. -/
theorem cell1_arrivals :
    iter 115 823186 = 1 ∧ iter 61 7408673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823186 ↔ P 7408673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 823186 = iter 114 7408673 := by
  decide +kernel
/-- Cell 2 at j = 357: u = 7 + 357*8 = 2863, B = 1649170, arrivals 154/124. -/
theorem cell2_arrivals :
    iter 154 1649170 = 1 ∧ iter 124 14842529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1649170 ↔ P 14842529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 1649170 = iter 153 14842529 := by
  decide +kernel
/-- Cell 3 at j = 357: u = 11 + 357*16 = 5723, B = 3296530, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 3296530 = 1 ∧ iter 117 29668769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3296530 ↔ P 29668769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 371279. -/
theorem cell3_meet : iter 19 3296530 = iter 19 29668769 := by
  decide +kernel
/-- Cell 4 at j = 357: u = 19 + 357*32 = 11443, B = 6591250, arrivals 137/83. -/
theorem cell4_arrivals :
    iter 137 6591250 = 1 ∧ iter 83 59321249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6591250 ↔ P 59321249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 6591250 = iter 136 59321249 := by
  decide +kernel
/-- Cell 5 at j = 357: u = 3 + 357*64 = 22851, B = 13162258, arrivals 114/138. -/
theorem cell5_arrivals :
    iter 114 13162258 = 1 ∧ iter 138 118460321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13162258 ↔ P 118460321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 13162258 = iter 137 118460321 := by
  decide +kernel
/-- Cell 6 at j = 357: u = 99 + 357*128 = 45795, B = 26378002, arrivals 139/82. -/
theorem cell6_arrivals :
    iter 139 26378002 = 1 ∧ iter 82 237402017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26378002 ↔ P 237402017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 26378002 ≠ iter k 237402017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 357: u = 35 + 357*256 = 91427, B = 52662034, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 52662034 = 1 ∧ iter 102 473958305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52662034 ↔ P 473958305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 92, value 11. -/
theorem cell7_meet : iter 92 52662034 = iter 92 473958305 := by
  decide +kernel
/-- Cell 8 at j = 357: u = 419 + 357*512 = 183203, B = 105525010, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 105525010 = 1 ∧ iter 141 949725089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105525010 ↔ P 949725089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 20. -/
theorem cell8_meet : iter 135 105525010 = iter 135 949725089 := by
  decide +kernel
/-- Cell 9 at j = 357: u = 675 + 357*1024 = 366243, B = 210956050, arrivals 104/237. -/
theorem cell9_arrivals :
    iter 104 210956050 = 1 ∧ iter 237 1898604449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210956050 ↔ P 1898604449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 210956050 ≠ iter k 1898604449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 357: u = 163 + 357*2048 = 731299, B = 421228306, arrivals 119/105. -/
theorem cell10_arrivals :
    iter 119 421228306 = 1 ∧ iter 105 3791054753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421228306 ↔ P 3791054753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 421228306 = iter 118 3791054753 := by
  decide +kernel
/-- Cell 11 at j = 357: u = 1187 + 357*4096 = 1463459, B = 842952466, arrivals 182/163. -/
theorem cell11_arrivals :
    iter 182 842952466 = 1 ∧ iter 163 7586572193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842952466 ↔ P 7586572193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 842952466 ≠ iter k 7586572193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 357: u = 7331 + 357*8192 = 2931875, B = 1688760082, arrivals 145/191. -/
theorem cell12_arrivals :
    iter 145 1688760082 = 1 ∧ iter 191 15198840737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1688760082 ↔ P 15198840737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 1688760082 = iter 190 15198840737 := by
  decide +kernel
/-- Cell 13 at j = 357: u = 3235 + 357*16384 = 5852323, B = 3370938130, arrivals 138/192. -/
theorem cell13_arrivals :
    iter 138 3370938130 = 1 ∧ iter 192 30338443169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3370938130 ↔ P 30338443169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 3370938130 = iter 191 30338443169 := by
  decide +kernel
/-- Cell 14 at j = 357: u = 11427 + 357*32768 = 11709603, B = 6744731410, arrivals 123/155. -/
theorem cell14_arrivals :
    iter 123 6744731410 = 1 ∧ iter 155 60702582689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6744731410 ↔ P 60702582689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 6744731410 = iter 154 60702582689 := by
  decide +kernel
/-- Cell 16 at j = 357: u = 27811 + 357*131072 = 46820515, B = 26968616722, arrivals 111/214. -/
theorem cell16_arrivals :
    iter 111 26968616722 = 1 ∧ iter 214 242717550497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26968616722 ↔ P 242717550497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26968616722 ≠ iter k 242717550497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 357: u = 224419 + 357*262144 = 93809827, B = 54034460434, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 54034460434 = 1 ∧ iter 158 486310143905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54034460434 ↔ P 486310143905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 115, value 2045. -/
theorem cell17_meet : iter 115 54034460434 = iter 115 486310143905 := by
  decide +kernel
/-- Cell 18 at j = 357: u = 93347 + 357*524288 = 187264163, B = 107864157970, arrivals 151/243. -/
theorem cell18_arrivals :
    iter 151 107864157970 = 1 ∧ iter 243 970777421729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107864157970 ↔ P 970777421729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 107864157970 = iter 242 970777421729 := by
  decide +kernel
/-- Cell 28 at j = 357: u = 409824419 + 357*452984832 = 162125409443, B = 93384235839250, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 93384235839250 = 1 ∧ iter 202 840458122553249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93384235839250 ↔ P 840458122553249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 2602803548. -/
theorem cell28_meet : iter 50 93384235839250 = iter 50 840458122553249 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 357: [0, 6, 9, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 411346 ≠ iter k 3702113 ∧
    iter k 26378002 ≠ iter k 237402017 ∧
    iter k 210956050 ≠ iter k 1898604449 ∧
    iter k 842952466 ≠ iter k 7586572193 ∧
    iter k 26968616722 ≠ iter k 242717550497 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ357
