set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1886.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1886, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1886 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1886.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1886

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










/-- Cell 0 at j = 1886: u = 0 + 1886*2 = 3772, B = 2172754, arrivals 110/110. -/
theorem cell0_arrivals :
    iter 110 2172754 = 1 ∧ iter 110 19554785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2172754 ↔ P 19554785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 367067. -/
theorem cell0_meet : iter 20 2172754 = iter 20 19554785 := by
  decide +kernel
/-- Cell 1 at j = 1886: u = 1 + 1886*4 = 7545, B = 4346002, arrivals 119/138. -/
theorem cell1_arrivals :
    iter 119 4346002 = 1 ∧ iter 138 39114017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4346002 ↔ P 39114017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4346002 ≠ iter k 39114017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1886: u = 7 + 1886*8 = 15095, B = 8694802, arrivals 158/204. -/
theorem cell2_arrivals :
    iter 158 8694802 = 1 ∧ iter 204 78253217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8694802 ↔ P 78253217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 8694802 = iter 203 78253217 := by
  decide +kernel
/-- Cell 3 at j = 1886: u = 11 + 1886*16 = 30187, B = 17387794, arrivals 159/159. -/
theorem cell3_arrivals :
    iter 159 17387794 = 1 ∧ iter 159 156490145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17387794 ↔ P 156490145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 3494. -/
theorem cell3_meet : iter 63 17387794 = iter 63 156490145 := by
  decide +kernel
/-- Cell 4 at j = 1886: u = 19 + 1886*32 = 60371, B = 34773778, arrivals 76/122. -/
theorem cell4_arrivals :
    iter 76 34773778 = 1 ∧ iter 122 312964001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34773778 ↔ P 312964001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 121, value 2. -/
theorem cell4_meet : iter 121 34773778 = iter 121 312964001 := by
  decide +kernel
/-- Cell 5 at j = 1886: u = 3 + 1886*64 = 120707, B = 69527314, arrivals 142/161. -/
theorem cell5_arrivals :
    iter 142 69527314 = 1 ∧ iter 161 625745825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69527314 ↔ P 625745825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69527314 ≠ iter k 625745825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1886: u = 99 + 1886*128 = 241507, B = 139108114, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 139108114 = 1 ∧ iter 162 1251973025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139108114 ↔ P 1251973025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 1568504. -/
theorem cell6_meet : iter 35 139108114 = iter 35 1251973025 := by
  decide +kernel
/-- Cell 7 at j = 1886: u = 35 + 1886*256 = 482851, B = 278122258, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 278122258 = 1 ∧ iter 125 2503100321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278122258 ↔ P 2503100321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 293996. -/
theorem cell7_meet : iter 40 278122258 = iter 40 2503100321 := by
  decide +kernel
/-- Cell 8 at j = 1886: u = 419 + 1886*512 = 966051, B = 556445458, arrivals 229/229. -/
theorem cell8_arrivals :
    iter 229 556445458 = 1 ∧ iter 229 5008009121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556445458 ↔ P 5008009121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 62670800. -/
theorem cell8_meet : iter 19 556445458 = iter 19 5008009121 := by
  decide +kernel
/-- Cell 9 at j = 1886: u = 675 + 1886*1024 = 1931939, B = 1112796946, arrivals 146/173. -/
theorem cell9_arrivals :
    iter 146 1112796946 = 1 ∧ iter 173 10015172513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112796946 ↔ P 10015172513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1112796946 ≠ iter k 10015172513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1886: u = 163 + 1886*2048 = 3862691, B = 2224910098, arrivals 139/174. -/
theorem cell10_arrivals :
    iter 139 2224910098 = 1 ∧ iter 174 20024190881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2224910098 ↔ P 20024190881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2224910098 ≠ iter k 20024190881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1886: u = 1187 + 1886*4096 = 7726243, B = 4450316050, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 4450316050 = 1 ∧ iter 148 40052844449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4450316050 ↔ P 40052844449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 35242445. -/
theorem cell11_meet : iter 26 4450316050 = iter 26 40052844449 := by
  decide +kernel
/-- Cell 12 at j = 1886: u = 7331 + 1886*8192 = 15457443, B = 8903487250, arrivals 168/157. -/
theorem cell12_arrivals :
    iter 168 8903487250 = 1 ∧ iter 157 80131385249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8903487250 ↔ P 80131385249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8903487250 ≠ iter k 80131385249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1886: u = 3235 + 1886*16384 = 30903459, B = 17800392466, arrivals 158/131. -/
theorem cell13_arrivals :
    iter 158 17800392466 = 1 ∧ iter 131 160203532193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17800392466 ↔ P 160203532193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17800392466 ≠ iter k 160203532193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1886: u = 11427 + 1886*32768 = 61811875, B = 35603640082, arrivals 132/189. -/
theorem cell14_arrivals :
    iter 132 35603640082 = 1 ∧ iter 189 320432760737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35603640082 ↔ P 320432760737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35603640082 ≠ iter k 320432760737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1886: u = 27811 + 1886*131072 = 247229603, B = 142404251410, arrivals 218/161. -/
theorem cell16_arrivals :
    iter 218 142404251410 = 1 ∧ iter 161 1281638262689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142404251410 ↔ P 1281638262689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 142404251410 ≠ iter k 1281638262689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1886: u = 224419 + 1886*262144 = 494628003, B = 284905729810, arrivals 173/230. -/
theorem cell17_arrivals :
    iter 173 284905729810 = 1 ∧ iter 230 2564151568289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284905729810 ↔ P 2564151568289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 284905729810 ≠ iter k 2564151568289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1886: u = 93347 + 1886*524288 = 988900515, B = 569606696722, arrivals 220/163. -/
theorem cell18_arrivals :
    iter 220 569606696722 = 1 ∧ iter 163 5126460270497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569606696722 ↔ P 5126460270497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 569606696722 ≠ iter k 5126460270497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1886: u = 409824419 + 1886*452984832 = 854739217571, B = 492329789320978, arrivals 282/244. -/
theorem cell28_arrivals :
    iter 282 492329789320978 = 1 ∧ iter 244 4430968103888801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492329789320978 ↔ P 4430968103888801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 281, value 2. -/
theorem cell28_meet : iter 281 492329789320978 = iter 281 4430968103888801 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1886: [1, 5, 9, 10, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4346002 ≠ iter k 39114017 ∧
    iter k 69527314 ≠ iter k 625745825 ∧
    iter k 1112796946 ≠ iter k 10015172513 ∧
    iter k 2224910098 ≠ iter k 20024190881 ∧
    iter k 8903487250 ≠ iter k 80131385249 ∧
    iter k 17800392466 ≠ iter k 160203532193 ∧
    iter k 35603640082 ≠ iter k 320432760737 ∧
    iter k 142404251410 ≠ iter k 1281638262689 ∧
    iter k 284905729810 ≠ iter k 2564151568289 ∧
    iter k 569606696722 ≠ iter k 5126460270497 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1886
