set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1462.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1462, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1462 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1462.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1462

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










/-- Cell 0 at j = 1462: u = 0 + 1462*2 = 2924, B = 1684306, arrivals 89/73. -/
theorem cell0_arrivals :
    iter 89 1684306 = 1 ∧ iter 73 15158753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1684306 ↔ P 15158753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 1684306 = iter 88 15158753 := by
  decide +kernel
/-- Cell 1 at j = 1462: u = 1 + 1462*4 = 5849, B = 3369106, arrivals 144/106. -/
theorem cell1_arrivals :
    iter 144 3369106 = 1 ∧ iter 106 30321953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3369106 ↔ P 30321953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 3369106 = iter 143 30321953 := by
  decide +kernel
/-- Cell 2 at j = 1462: u = 7 + 1462*8 = 11703, B = 6741010, arrivals 53/137. -/
theorem cell2_arrivals :
    iter 53 6741010 = 1 ∧ iter 137 60669089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6741010 ↔ P 60669089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6741010 = iter 136 60669089 := by
  decide +kernel
/-- Cell 3 at j = 1462: u = 11 + 1462*16 = 23403, B = 13480210, arrivals 157/76. -/
theorem cell3_arrivals :
    iter 157 13480210 = 1 ∧ iter 76 121321889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13480210 ↔ P 121321889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13480210 ≠ iter k 121321889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1462: u = 19 + 1462*32 = 46803, B = 26958610, arrivals 82/158. -/
theorem cell4_arrivals :
    iter 82 26958610 = 1 ∧ iter 158 242627489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26958610 ↔ P 242627489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 26958610 = iter 157 242627489 := by
  decide +kernel
/-- Cell 5 at j = 1462: u = 3 + 1462*64 = 93571, B = 53896978, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 53896978 = 1 ∧ iter 167 485072801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53896978 ↔ P 485072801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 2960165. -/
theorem cell5_meet : iter 66 53896978 = iter 66 485072801 := by
  decide +kernel
/-- Cell 6 at j = 1462: u = 99 + 1462*128 = 187235, B = 107847442, arrivals 79/79. -/
theorem cell6_arrivals :
    iter 79 107847442 = 1 ∧ iter 79 970626977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107847442 ↔ P 970626977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 12970937. -/
theorem cell6_meet : iter 30 107847442 = iter 30 970626977 := by
  decide +kernel
/-- Cell 7 at j = 1462: u = 35 + 1462*256 = 374307, B = 215600914, arrivals 112/169. -/
theorem cell7_arrivals :
    iter 112 215600914 = 1 ∧ iter 169 1940408225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215600914 ↔ P 1940408225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 215600914 ≠ iter k 1940408225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1462: u = 419 + 1462*512 = 748963, B = 431402770, arrivals 162/165. -/
theorem cell8_arrivals :
    iter 162 431402770 = 1 ∧ iter 165 3882624929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431402770 ↔ P 3882624929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 431402770 ≠ iter k 3882624929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1462: u = 675 + 1462*1024 = 1497763, B = 862711570, arrivals 114/182. -/
theorem cell9_arrivals :
    iter 114 862711570 = 1 ∧ iter 182 7764404129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862711570 ↔ P 7764404129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 862711570 = iter 181 7764404129 := by
  decide +kernel
/-- Cell 10 at j = 1462: u = 163 + 1462*2048 = 2994339, B = 1724739346, arrivals 99/115. -/
theorem cell10_arrivals :
    iter 99 1724739346 = 1 ∧ iter 115 15522654113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1724739346 ↔ P 15522654113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 2. -/
theorem cell10_meet : iter 114 1724739346 = iter 114 15522654113 := by
  decide +kernel
/-- Cell 11 at j = 1462: u = 1187 + 1462*4096 = 5989539, B = 3449974546, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 3449974546 = 1 ∧ iter 116 31049770913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3449974546 ↔ P 31049770913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 1153892. -/
theorem cell11_meet : iter 48 3449974546 = iter 48 31049770913 := by
  decide +kernel
/-- Cell 12 at j = 1462: u = 7331 + 1462*8192 = 11984035, B = 6902804242, arrivals 120/166. -/
theorem cell12_arrivals :
    iter 120 6902804242 = 1 ∧ iter 166 62125238177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6902804242 ↔ P 62125238177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6902804242 = iter 165 62125238177 := by
  decide +kernel
/-- Cell 13 at j = 1462: u = 3235 + 1462*16384 = 23956643, B = 13799026450, arrivals 118/167. -/
theorem cell13_arrivals :
    iter 118 13799026450 = 1 ∧ iter 167 124191238049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13799026450 ↔ P 124191238049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13799026450 ≠ iter k 124191238049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1462: u = 11427 + 1462*32768 = 47918243, B = 27600908050, arrivals 103/187. -/
theorem cell14_arrivals :
    iter 103 27600908050 = 1 ∧ iter 187 248408172449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27600908050 ↔ P 248408172449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 27600908050 = iter 186 248408172449 := by
  decide +kernel
/-- Cell 16 at j = 1462: u = 27811 + 1462*131072 = 191655075, B = 110393323282, arrivals 105/173. -/
theorem cell16_arrivals :
    iter 105 110393323282 = 1 ∧ iter 173 993539909537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110393323282 ↔ P 993539909537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 110393323282 = iter 172 993539909537 := by
  decide +kernel
/-- Cell 17 at j = 1462: u = 224419 + 1462*262144 = 383478947, B = 220883873554, arrivals 141/198. -/
theorem cell17_arrivals :
    iter 141 220883873554 = 1 ∧ iter 198 1987954861985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220883873554 ↔ P 1987954861985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 220883873554 ≠ iter k 1987954861985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1462: u = 93347 + 1462*524288 = 766602403, B = 441562984210, arrivals 175/161. -/
theorem cell18_arrivals :
    iter 175 441562984210 = 1 ∧ iter 161 3974066857889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441562984210 ↔ P 3974066857889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 441562984210 = iter 174 3974066857889 := by
  decide +kernel
/-- Cell 28 at j = 1462: u = 409824419 + 1462*452984832 = 662673648803, B = 381700021710610, arrivals 212/234. -/
theorem cell28_arrivals :
    iter 212 381700021710610 = 1 ∧ iter 234 3435300195395489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381700021710610 ↔ P 3435300195395489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 381700021710610 = iter 233 3435300195395489 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1462: [3, 7, 8, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13480210 ≠ iter k 121321889 ∧
    iter k 215600914 ≠ iter k 1940408225 ∧
    iter k 431402770 ≠ iter k 3882624929 ∧
    iter k 13799026450 ≠ iter k 124191238049 ∧
    iter k 220883873554 ≠ iter k 1987954861985 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1462
