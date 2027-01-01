set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3258.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3258, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3258 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3258.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3258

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










/-- Cell 0 at j = 3258: u = 0 + 3258*2 = 6516, B = 3753298, arrivals 95/122. -/
theorem cell0_arrivals :
    iter 95 3753298 = 1 ∧ iter 122 33779681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3753298 ↔ P 33779681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3753298 ≠ iter k 33779681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3258: u = 1 + 3258*4 = 13033, B = 7507090, arrivals 77/123. -/
theorem cell1_arrivals :
    iter 77 7507090 = 1 ∧ iter 123 67563809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7507090 ↔ P 67563809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7507090 = iter 122 67563809 := by
  decide +kernel
/-- Cell 2 at j = 3258: u = 7 + 3258*8 = 26071, B = 15016978, arrivals 78/181. -/
theorem cell2_arrivals :
    iter 78 15016978 = 1 ∧ iter 181 135152801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15016978 ↔ P 135152801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15016978 ≠ iter k 135152801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3258: u = 11 + 3258*16 = 52139, B = 30032146, arrivals 93/266. -/
theorem cell3_arrivals :
    iter 93 30032146 = 1 ∧ iter 266 270289313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30032146 ↔ P 270289313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30032146 ≠ iter k 270289313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3258: u = 19 + 3258*32 = 104275, B = 60062482, arrivals 126/94. -/
theorem cell4_arrivals :
    iter 126 60062482 = 1 ∧ iter 94 540562337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60062482 ↔ P 540562337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 60062482 = iter 125 540562337 := by
  decide +kernel
/-- Cell 5 at j = 3258: u = 3 + 3258*64 = 208515, B = 120104722, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 120104722 = 1 ∧ iter 100 1080942497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120104722 ↔ P 1080942497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 1084610. -/
theorem cell5_meet : iter 48 120104722 = iter 48 1080942497 := by
  decide +kernel
/-- Cell 6 at j = 3258: u = 99 + 3258*128 = 417123, B = 240262930, arrivals 185/112. -/
theorem cell6_arrivals :
    iter 185 240262930 = 1 ∧ iter 112 2162366369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240262930 ↔ P 2162366369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 240262930 ≠ iter k 2162366369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3258: u = 35 + 3258*256 = 834083, B = 480431890, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 480431890 = 1 ∧ iter 83 4323887009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480431890 ↔ P 4323887009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 11413748. -/
theorem cell7_meet : iter 26 480431890 = iter 26 4323887009 := by
  decide +kernel
/-- Cell 8 at j = 3258: u = 419 + 3258*512 = 1668515, B = 961064722, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 961064722 = 1 ∧ iter 130 8649582497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961064722 ↔ P 8649582497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 16254614. -/
theorem cell8_meet : iter 36 961064722 = iter 36 8649582497 := by
  decide +kernel
/-- Cell 9 at j = 3258: u = 675 + 3258*1024 = 3336867, B = 1922035474, arrivals 272/272. -/
theorem cell9_arrivals :
    iter 272 1922035474 = 1 ∧ iter 272 17298319265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1922035474 ↔ P 17298319265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 27428321. -/
theorem cell9_meet : iter 41 1922035474 = iter 41 17298319265 := by
  decide +kernel
/-- Cell 10 at j = 3258: u = 163 + 3258*2048 = 6672547, B = 3843387154, arrivals 100/273. -/
theorem cell10_arrivals :
    iter 100 3843387154 = 1 ∧ iter 273 34590484385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3843387154 ↔ P 34590484385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3843387154 ≠ iter k 34590484385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3258: u = 1187 + 3258*4096 = 13345955, B = 7687270162, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 7687270162 = 1 ∧ iter 133 69185431457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7687270162 ↔ P 69185431457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 91314254. -/
theorem cell11_meet : iter 27 7687270162 = iter 27 69185431457 := by
  decide +kernel
/-- Cell 12 at j = 3258: u = 7331 + 3258*8192 = 26696867, B = 15377395474, arrivals 210/172. -/
theorem cell12_arrivals :
    iter 210 15377395474 = 1 ∧ iter 172 138396559265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15377395474 ↔ P 138396559265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15377395474 = iter 209 138396559265 := by
  decide +kernel
/-- Cell 13 at j = 3258: u = 3235 + 3258*16384 = 53382307, B = 30748208914, arrivals 173/219. -/
theorem cell13_arrivals :
    iter 173 30748208914 = 1 ∧ iter 219 276733880225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30748208914 ↔ P 276733880225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 30748208914 = iter 218 276733880225 := by
  decide +kernel
/-- Cell 14 at j = 3258: u = 11427 + 3258*32768 = 106769571, B = 61499272978, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 61499272978 = 1 ∧ iter 193 553493456801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61499272978 ↔ P 553493456801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 63, value 37066511. -/
theorem cell14_meet : iter 63 61499272978 = iter 63 553493456801 := by
  decide +kernel
/-- Cell 16 at j = 3258: u = 27811 + 3258*131072 = 427060387, B = 245986782994, arrivals 206/260. -/
theorem cell16_arrivals :
    iter 206 245986782994 = 1 ∧ iter 260 2213881046945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245986782994 ↔ P 2213881046945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 259, value 2. -/
theorem cell16_meet : iter 259 245986782994 = iter 259 2213881046945 := by
  decide +kernel
/-- Cell 17 at j = 3258: u = 224419 + 3258*262144 = 854289571, B = 492070792978, arrivals 234/177. -/
theorem cell17_arrivals :
    iter 234 492070792978 = 1 ∧ iter 177 4428637136801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492070792978 ↔ P 4428637136801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 492070792978 ≠ iter k 4428637136801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3258: u = 93347 + 3258*524288 = 1708223651, B = 983936823058, arrivals 94/205. -/
theorem cell18_arrivals :
    iter 94 983936823058 = 1 ∧ iter 205 8855431407521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983936823058 ↔ P 8855431407521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 983936823058 ≠ iter k 8855431407521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3258: u = 409824419 + 3258*452984832 = 1476234407075, B = 850311018475282, arrivals 202/229. -/
theorem cell28_arrivals :
    iter 202 850311018475282 = 1 ∧ iter 229 7652799166277537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850311018475282 ↔ P 7652799166277537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 850311018475282 ≠ iter k 7652799166277537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3258: [0, 2, 3, 6, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3753298 ≠ iter k 33779681 ∧
    iter k 15016978 ≠ iter k 135152801 ∧
    iter k 30032146 ≠ iter k 270289313 ∧
    iter k 240262930 ≠ iter k 2162366369 ∧
    iter k 3843387154 ≠ iter k 34590484385 ∧
    iter k 492070792978 ≠ iter k 4428637136801 ∧
    iter k 983936823058 ≠ iter k 8855431407521 ∧
    iter k 850311018475282 ≠ iter k 7652799166277537 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3258
