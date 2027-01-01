set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3741.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3741, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3741 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3741.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3741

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










/-- Cell 0 at j = 3741: u = 0 + 3741*2 = 7482, B = 4309714, arrivals 111/81. -/
theorem cell0_arrivals :
    iter 111 4309714 = 1 ∧ iter 81 38787425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4309714 ↔ P 38787425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4309714 = iter 110 38787425 := by
  decide +kernel
/-- Cell 1 at j = 3741: u = 1 + 3741*4 = 14965, B = 8619922, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 8619922 = 1 ∧ iter 85 77579297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8619922 ↔ P 77579297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 9731. -/
theorem cell1_meet : iter 51 8619922 = iter 51 77579297 := by
  decide +kernel
/-- Cell 2 at j = 3741: u = 7 + 3741*8 = 29935, B = 17242642, arrivals 86/135. -/
theorem cell2_arrivals :
    iter 86 17242642 = 1 ∧ iter 135 155183777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17242642 ↔ P 155183777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17242642 ≠ iter k 155183777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3741: u = 11 + 3741*16 = 59867, B = 34483474, arrivals 84/114. -/
theorem cell3_arrivals :
    iter 84 34483474 = 1 ∧ iter 114 310351265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34483474 ↔ P 310351265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 34483474 = iter 113 310351265 := by
  decide +kernel
/-- Cell 4 at j = 3741: u = 19 + 3741*32 = 119731, B = 68965138, arrivals 85/199. -/
theorem cell4_arrivals :
    iter 85 68965138 = 1 ∧ iter 199 620686241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68965138 ↔ P 620686241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 68965138 = iter 198 620686241 := by
  decide +kernel
/-- Cell 5 at j = 3741: u = 3 + 3741*64 = 239427, B = 137910034, arrivals 124/154. -/
theorem cell5_arrivals :
    iter 124 137910034 = 1 ∧ iter 154 1241190305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137910034 ↔ P 1241190305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 137910034 = iter 153 1241190305 := by
  decide +kernel
/-- Cell 6 at j = 3741: u = 99 + 3741*128 = 478947, B = 275873554, arrivals 117/139. -/
theorem cell6_arrivals :
    iter 117 275873554 = 1 ∧ iter 139 2482861985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275873554 ↔ P 2482861985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 275873554 = iter 138 2482861985 := by
  decide +kernel
/-- Cell 7 at j = 3741: u = 35 + 3741*256 = 957731, B = 551653138, arrivals 118/145. -/
theorem cell7_arrivals :
    iter 118 551653138 = 1 ∧ iter 145 4964878241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551653138 ↔ P 4964878241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 551653138 ≠ iter k 4964878241 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3741: u = 419 + 3741*512 = 1915811, B = 1103507218, arrivals 165/119. -/
theorem cell8_arrivals :
    iter 165 1103507218 = 1 ∧ iter 119 9931564961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103507218 ↔ P 9931564961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1103507218 = iter 164 9931564961 := by
  decide +kernel
/-- Cell 9 at j = 3741: u = 675 + 3741*1024 = 3831459, B = 2206920466, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2206920466 = 1 ∧ iter 128 19862284193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2206920466 ↔ P 19862284193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 5905082. -/
theorem cell9_meet : iter 45 2206920466 = iter 45 19862284193 := by
  decide +kernel
/-- Cell 10 at j = 3741: u = 163 + 3741*2048 = 7661731, B = 4413157138, arrivals 94/159. -/
theorem cell10_arrivals :
    iter 94 4413157138 = 1 ∧ iter 159 39718414241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4413157138 ↔ P 39718414241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4413157138 ≠ iter k 39718414241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3741: u = 1187 + 3741*4096 = 15324323, B = 8826810130, arrivals 144/271. -/
theorem cell11_arrivals :
    iter 144 8826810130 = 1 ∧ iter 271 79441291169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8826810130 ↔ P 79441291169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8826810130 ≠ iter k 79441291169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3741: u = 7331 + 3741*8192 = 30653603, B = 17656475410, arrivals 96/131. -/
theorem cell12_arrivals :
    iter 96 17656475410 = 1 ∧ iter 131 158908278689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17656475410 ↔ P 158908278689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17656475410 ≠ iter k 158908278689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3741: u = 3235 + 3741*16384 = 61295779, B = 35306368786, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 35306368786 = 1 ∧ iter 162 317757319073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35306368786 ↔ P 317757319073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 74642654. -/
theorem cell13_meet : iter 39 35306368786 = iter 39 317757319073 := by
  decide +kernel
/-- Cell 14 at j = 3741: u = 11427 + 3741*32768 = 122596515, B = 70615592722, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 70615592722 = 1 ∧ iter 125 635540334497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70615592722 ↔ P 635540334497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 53141303. -/
theorem cell14_meet : iter 50 70615592722 = iter 50 635540334497 := by
  decide +kernel
/-- Cell 16 at j = 3741: u = 27811 + 3741*131072 = 490368163, B = 282452061970, arrivals 165/181. -/
theorem cell16_arrivals :
    iter 165 282452061970 = 1 ∧ iter 181 2542068557729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282452061970 ↔ P 2542068557729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 282452061970 = iter 180 2542068557729 := by
  decide +kernel
/-- Cell 17 at j = 3741: u = 224419 + 3741*262144 = 980905123, B = 565001350930, arrivals 98/231. -/
theorem cell17_arrivals :
    iter 98 565001350930 = 1 ∧ iter 231 5085012158369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565001350930 ↔ P 5085012158369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 565001350930 ≠ iter k 5085012158369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3741: u = 93347 + 3741*524288 = 1961454755, B = 1129797938962, arrivals 167/343. -/
theorem cell18_arrivals :
    iter 167 1129797938962 = 1 ∧ iter 343 10168181450657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129797938962 ↔ P 10168181450657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 342, value 2. -/
theorem cell18_meet : iter 342 1129797938962 = iter 342 10168181450657 := by
  decide +kernel
/-- Cell 28 at j = 3741: u = 409824419 + 3741*452984832 = 1695026080931, B = 976335022616338, arrivals 237/156. -/
theorem cell28_arrivals :
    iter 237 976335022616338 = 1 ∧ iter 156 8787015203547041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976335022616338 ↔ P 8787015203547041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 976335022616338 ≠ iter k 8787015203547041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3741: [2, 7, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17242642 ≠ iter k 155183777 ∧
    iter k 551653138 ≠ iter k 4964878241 ∧
    iter k 4413157138 ≠ iter k 39718414241 ∧
    iter k 8826810130 ≠ iter k 79441291169 ∧
    iter k 17656475410 ≠ iter k 158908278689 ∧
    iter k 565001350930 ≠ iter k 5085012158369 ∧
    iter k 976335022616338 ≠ iter k 8787015203547041 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3741
