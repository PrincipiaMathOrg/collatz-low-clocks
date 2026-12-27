set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2239.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2239, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2239 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2239.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2239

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










/-- Cell 0 at j = 2239: u = 0 + 2239*2 = 4478, B = 2579410, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2579410 = 1 ∧ iter 142 23214689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2579410 ↔ P 23214689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 20. -/
theorem cell0_meet : iter 136 2579410 = iter 136 23214689 := by
  decide +kernel
/-- Cell 1 at j = 2239: u = 1 + 2239*4 = 8957, B = 5159314, arrivals 70/59. -/
theorem cell1_arrivals :
    iter 70 5159314 = 1 ∧ iter 59 46433825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5159314 ↔ P 46433825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5159314 ≠ iter k 46433825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2239: u = 7 + 2239*8 = 17919, B = 10321426, arrivals 55/125. -/
theorem cell2_arrivals :
    iter 55 10321426 = 1 ∧ iter 125 92892833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10321426 ↔ P 92892833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 10321426 = iter 124 92892833 := by
  decide +kernel
/-- Cell 3 at j = 2239: u = 11 + 2239*16 = 35835, B = 20641042, arrivals 80/80. -/
theorem cell3_arrivals :
    iter 80 20641042 = 1 ∧ iter 80 185769377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20641042 ↔ P 185769377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 980750. -/
theorem cell3_meet : iter 25 20641042 = iter 25 185769377 := by
  decide +kernel
/-- Cell 4 at j = 2239: u = 19 + 2239*32 = 71667, B = 41280274, arrivals 192/130. -/
theorem cell4_arrivals :
    iter 192 41280274 = 1 ∧ iter 130 371522465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41280274 ↔ P 371522465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 41280274 = iter 191 371522465 := by
  decide +kernel
/-- Cell 5 at j = 2239: u = 3 + 2239*64 = 143299, B = 82540306, arrivals 147/147. -/
theorem cell5_arrivals :
    iter 147 82540306 = 1 ∧ iter 147 742862753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82540306 ↔ P 742862753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 49754. -/
theorem cell5_meet : iter 63 82540306 = iter 63 742862753 := by
  decide +kernel
/-- Cell 6 at j = 2239: u = 99 + 2239*128 = 286691, B = 165134098, arrivals 194/94. -/
theorem cell6_arrivals :
    iter 194 165134098 = 1 ∧ iter 94 1486206881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165134098 ↔ P 1486206881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 165134098 = iter 193 1486206881 := by
  decide +kernel
/-- Cell 7 at j = 2239: u = 35 + 2239*256 = 573219, B = 330174226, arrivals 206/206. -/
theorem cell7_arrivals :
    iter 206 330174226 = 1 ∧ iter 206 2971568033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330174226 ↔ P 2971568033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 74373086. -/
theorem cell7_meet : iter 18 330174226 = iter 18 2971568033 := by
  decide +kernel
/-- Cell 8 at j = 2239: u = 419 + 2239*512 = 1146787, B = 660549394, arrivals 131/150. -/
theorem cell8_arrivals :
    iter 131 660549394 = 1 ∧ iter 150 5944944545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660549394 ↔ P 5944944545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 660549394 ≠ iter k 5944944545 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2239: u = 675 + 2239*1024 = 2293411, B = 1321004818, arrivals 97/227. -/
theorem cell9_arrivals :
    iter 97 1321004818 = 1 ∧ iter 227 11889043361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1321004818 ↔ P 11889043361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 226, value 2. -/
theorem cell9_meet : iter 226 1321004818 = iter 226 11889043361 := by
  decide +kernel
/-- Cell 10 at j = 2239: u = 163 + 2239*2048 = 4585635, B = 2641325842, arrivals 190/190. -/
theorem cell10_arrivals :
    iter 190 2641325842 = 1 ∧ iter 190 23771932577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2641325842 ↔ P 23771932577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 90, value 18911. -/
theorem cell10_meet : iter 90 2641325842 = iter 90 23771932577 := by
  decide +kernel
/-- Cell 11 at j = 2239: u = 1187 + 2239*4096 = 9172131, B = 5283147538, arrivals 99/134. -/
theorem cell11_arrivals :
    iter 99 5283147538 = 1 ∧ iter 134 47548327841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5283147538 ↔ P 47548327841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5283147538 ≠ iter k 47548327841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2239: u = 7331 + 2239*8192 = 18349219, B = 10569150226, arrivals 65/154. -/
theorem cell12_arrivals :
    iter 65 10569150226 = 1 ∧ iter 154 95122352033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10569150226 ↔ P 95122352033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10569150226 ≠ iter k 95122352033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2239: u = 3235 + 2239*16384 = 36687011, B = 21131718418, arrivals 155/201. -/
theorem cell13_arrivals :
    iter 155 21131718418 = 1 ∧ iter 201 190185465761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21131718418 ↔ P 190185465761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21131718418 = iter 200 190185465761 := by
  decide +kernel
/-- Cell 14 at j = 2239: u = 11427 + 2239*32768 = 73378979, B = 42266291986, arrivals 102/175. -/
theorem cell14_arrivals :
    iter 102 42266291986 = 1 ∧ iter 175 380396627873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42266291986 ↔ P 380396627873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42266291986 ≠ iter k 380396627873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2239: u = 27811 + 2239*131072 = 293498019, B = 169054859026, arrivals 158/215. -/
theorem cell16_arrivals :
    iter 158 169054859026 = 1 ∧ iter 215 1521493731233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169054859026 ↔ P 1521493731233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 169054859026 ≠ iter k 1521493731233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2239: u = 224419 + 2239*262144 = 587164835, B = 338206945042, arrivals 159/105. -/
theorem cell17_arrivals :
    iter 159 338206945042 = 1 ∧ iter 105 3043862505377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338206945042 ↔ P 3043862505377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 338206945042 = iter 158 3043862505377 := by
  decide +kernel
/-- Cell 18 at j = 2239: u = 93347 + 2239*524288 = 1173974179, B = 676209127186, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 676209127186 = 1 ∧ iter 144 6085882144673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676209127186 ↔ P 6085882144673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 89350103. -/
theorem cell18_meet : iter 43 676209127186 = iter 43 6085882144673 := by
  decide +kernel
/-- Cell 28 at j = 2239: u = 409824419 + 2239*452984832 = 1014642863267, B = 584434289241874, arrivals 314/165. -/
theorem cell28_arrivals :
    iter 314 584434289241874 = 1 ∧ iter 165 5259908603176865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584434289241874 ↔ P 5259908603176865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 584434289241874 ≠ iter k 5259908603176865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2239: [1, 8, 11, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5159314 ≠ iter k 46433825 ∧
    iter k 660549394 ≠ iter k 5944944545 ∧
    iter k 5283147538 ≠ iter k 47548327841 ∧
    iter k 10569150226 ≠ iter k 95122352033 ∧
    iter k 42266291986 ≠ iter k 380396627873 ∧
    iter k 169054859026 ≠ iter k 1521493731233 ∧
    iter k 584434289241874 ≠ iter k 5259908603176865 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2239
