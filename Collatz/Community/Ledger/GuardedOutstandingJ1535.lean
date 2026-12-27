set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1535.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1535, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1535 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1535.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1535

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










/-- Cell 0 at j = 1535: u = 0 + 1535*2 = 3070, B = 1768402, arrivals 113/165. -/
theorem cell0_arrivals :
    iter 113 1768402 = 1 ∧ iter 165 15915617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1768402 ↔ P 15915617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 1768402 = iter 164 15915617 := by
  decide +kernel
/-- Cell 1 at j = 1535: u = 1 + 1535*4 = 6141, B = 3537298, arrivals 171/52. -/
theorem cell1_arrivals :
    iter 171 3537298 = 1 ∧ iter 52 31835681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3537298 ↔ P 31835681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3537298 ≠ iter k 31835681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1535: u = 7 + 1535*8 = 12287, B = 7077394, arrivals 126/172. -/
theorem cell2_arrivals :
    iter 126 7077394 = 1 ∧ iter 172 63696545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7077394 ↔ P 63696545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 7077394 = iter 171 63696545 := by
  decide +kernel
/-- Cell 3 at j = 1535: u = 11 + 1535*16 = 24571, B = 14152978, arrivals 146/116. -/
theorem cell3_arrivals :
    iter 146 14152978 = 1 ∧ iter 116 127376801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14152978 ↔ P 127376801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 14152978 = iter 145 127376801 := by
  decide +kernel
/-- Cell 4 at j = 1535: u = 19 + 1535*32 = 49139, B = 28304146, arrivals 128/169. -/
theorem cell4_arrivals :
    iter 128 28304146 = 1 ∧ iter 169 254737313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28304146 ↔ P 254737313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28304146 ≠ iter k 254737313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1535: u = 3 + 1535*64 = 98243, B = 56588050, arrivals 148/91. -/
theorem cell5_arrivals :
    iter 148 56588050 = 1 ∧ iter 91 509292449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56588050 ↔ P 509292449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56588050 ≠ iter k 509292449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1535: u = 99 + 1535*128 = 196579, B = 113229586, arrivals 111/149. -/
theorem cell6_arrivals :
    iter 111 113229586 = 1 ∧ iter 149 1019066273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113229586 ↔ P 1019066273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 113229586 = iter 148 1019066273 := by
  decide +kernel
/-- Cell 7 at j = 1535: u = 35 + 1535*256 = 392995, B = 226365202, arrivals 196/196. -/
theorem cell7_arrivals :
    iter 196 226365202 = 1 ∧ iter 196 2037286817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226365202 ↔ P 2037286817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 50989682. -/
theorem cell7_meet : iter 18 226365202 = iter 18 2037286817 := by
  decide +kernel
/-- Cell 8 at j = 1535: u = 419 + 1535*512 = 786339, B = 452931346, arrivals 178/121. -/
theorem cell8_arrivals :
    iter 178 452931346 = 1 ∧ iter 121 4076382113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452931346 ↔ P 4076382113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 452931346 ≠ iter k 4076382113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1535: u = 675 + 1535*1024 = 1572515, B = 905768722, arrivals 95/152. -/
theorem cell9_arrivals :
    iter 95 905768722 = 1 ∧ iter 152 8151918497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905768722 ↔ P 8151918497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 905768722 ≠ iter k 8151918497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1535: u = 163 + 1535*2048 = 3143843, B = 1810853650, arrivals 199/161. -/
theorem cell10_arrivals :
    iter 199 1810853650 = 1 ∧ iter 161 16297682849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1810853650 ↔ P 16297682849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 198, value 2. -/
theorem cell10_meet : iter 198 1810853650 = iter 198 16297682849 := by
  decide +kernel
/-- Cell 11 at j = 1535: u = 1187 + 1535*4096 = 6288547, B = 3622203154, arrivals 162/162. -/
theorem cell11_arrivals :
    iter 162 3622203154 = 1 ∧ iter 162 32599828385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3622203154 ↔ P 32599828385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 11684. -/
theorem cell11_meet : iter 107 3622203154 = iter 107 32599828385 := by
  decide +kernel
/-- Cell 12 at j = 1535: u = 7331 + 1535*8192 = 12582051, B = 7247261458, arrivals 128/304. -/
theorem cell12_arrivals :
    iter 128 7247261458 = 1 ∧ iter 304 65225353121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7247261458 ↔ P 65225353121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 303, value 2. -/
theorem cell12_meet : iter 303 7247261458 = iter 303 65225353121 := by
  decide +kernel
/-- Cell 13 at j = 1535: u = 3235 + 1535*16384 = 25152675, B = 14487940882, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 14487940882 = 1 ∧ iter 156 130391467937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14487940882 ↔ P 130391467937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 137832995. -/
theorem cell13_meet : iter 40 14487940882 = iter 40 130391467937 := by
  decide +kernel
/-- Cell 14 at j = 1535: u = 11427 + 1535*32768 = 50310307, B = 28978736914, arrivals 165/325. -/
theorem cell14_arrivals :
    iter 165 28978736914 = 1 ∧ iter 325 260808632225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28978736914 ↔ P 260808632225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 324, value 2. -/
theorem cell14_meet : iter 324 28978736914 = iter 324 260808632225 := by
  decide +kernel
/-- Cell 16 at j = 1535: u = 27811 + 1535*131072 = 201223331, B = 115904638738, arrivals 186/167. -/
theorem cell16_arrivals :
    iter 186 115904638738 = 1 ∧ iter 167 1043141748641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115904638738 ↔ P 1043141748641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 115904638738 ≠ iter k 1043141748641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1535: u = 224419 + 1535*262144 = 402615459, B = 231906504466, arrivals 187/182. -/
theorem cell17_arrivals :
    iter 187 231906504466 = 1 ∧ iter 182 2087158540193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231906504466 ↔ P 2087158540193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 231906504466 ≠ iter k 2087158540193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1535: u = 93347 + 1535*524288 = 804875427, B = 463608246034, arrivals 188/253. -/
theorem cell18_arrivals :
    iter 188 463608246034 = 1 ∧ iter 253 4172474214305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463608246034 ↔ P 4172474214305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 463608246034 ≠ iter k 4172474214305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1535: u = 409824419 + 1535*452984832 = 695741541539, B = 400747127926546, arrivals 185/193. -/
theorem cell28_arrivals :
    iter 185 400747127926546 = 1 ∧ iter 193 3606724151338913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400747127926546 ↔ P 3606724151338913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 400747127926546 = iter 192 3606724151338913 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1535: [1, 4, 5, 8, 9, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3537298 ≠ iter k 31835681 ∧
    iter k 28304146 ≠ iter k 254737313 ∧
    iter k 56588050 ≠ iter k 509292449 ∧
    iter k 452931346 ≠ iter k 4076382113 ∧
    iter k 905768722 ≠ iter k 8151918497 ∧
    iter k 115904638738 ≠ iter k 1043141748641 ∧
    iter k 231906504466 ≠ iter k 2087158540193 ∧
    iter k 463608246034 ≠ iter k 4172474214305 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1535
