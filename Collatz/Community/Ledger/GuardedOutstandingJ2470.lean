set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2470.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2470, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2470 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2470.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2470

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










/-- Cell 0 at j = 2470: u = 0 + 2470*2 = 4940, B = 2845522, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 2845522 = 1 ∧ iter 139 25609697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2845522 ↔ P 25609697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 324857. -/
theorem cell0_meet : iter 38 2845522 = iter 38 25609697 := by
  decide +kernel
/-- Cell 1 at j = 2470: u = 1 + 2470*4 = 9881, B = 5691538, arrivals 113/86. -/
theorem cell1_arrivals :
    iter 113 5691538 = 1 ∧ iter 86 51223841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5691538 ↔ P 51223841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5691538 ≠ iter k 51223841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2470: u = 7 + 2470*8 = 19767, B = 11385874, arrivals 71/179. -/
theorem cell2_arrivals :
    iter 71 11385874 = 1 ∧ iter 179 102472865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11385874 ↔ P 102472865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 11385874 = iter 178 102472865 := by
  decide +kernel
/-- Cell 3 at j = 2470: u = 11 + 2470*16 = 39531, B = 22769938, arrivals 88/180. -/
theorem cell3_arrivals :
    iter 88 22769938 = 1 ∧ iter 180 204929441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22769938 ↔ P 204929441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 22769938 = iter 179 204929441 := by
  decide +kernel
/-- Cell 4 at j = 2470: u = 19 + 2470*32 = 79059, B = 45538066, arrivals 162/124. -/
theorem cell4_arrivals :
    iter 162 45538066 = 1 ∧ iter 124 409842593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45538066 ↔ P 409842593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 45538066 = iter 161 409842593 := by
  decide +kernel
/-- Cell 5 at j = 2470: u = 3 + 2470*64 = 158083, B = 91055890, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 91055890 = 1 ∧ iter 106 819503009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91055890 ↔ P 819503009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 17305913. -/
theorem cell5_meet : iter 23 91055890 = iter 23 819503009 := by
  decide +kernel
/-- Cell 6 at j = 2470: u = 99 + 2470*128 = 316259, B = 182165266, arrivals 145/191. -/
theorem cell6_arrivals :
    iter 145 182165266 = 1 ∧ iter 191 1639487393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182165266 ↔ P 1639487393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 182165266 = iter 190 1639487393 := by
  decide +kernel
/-- Cell 7 at j = 2470: u = 35 + 2470*256 = 632355, B = 364236562, arrivals 111/138. -/
theorem cell7_arrivals :
    iter 111 364236562 = 1 ∧ iter 138 3278129057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364236562 ↔ P 3278129057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 364236562 ≠ iter k 3278129057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2470: u = 419 + 2470*512 = 1265059, B = 728674066, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 728674066 = 1 ∧ iter 147 6558066593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728674066 ↔ P 6558066593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 1369352. -/
theorem cell8_meet : iter 36 728674066 = iter 36 6558066593 := by
  decide +kernel
/-- Cell 9 at j = 2470: u = 675 + 2470*1024 = 2529955, B = 1457254162, arrivals 186/148. -/
theorem cell9_arrivals :
    iter 186 1457254162 = 1 ∧ iter 148 13115287457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1457254162 ↔ P 13115287457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1457254162 = iter 185 13115287457 := by
  decide +kernel
/-- Cell 10 at j = 2470: u = 163 + 2470*2048 = 5058723, B = 2913824530, arrivals 149/163. -/
theorem cell10_arrivals :
    iter 149 2913824530 = 1 ∧ iter 163 26224420769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2913824530 ↔ P 26224420769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 2913824530 = iter 162 26224420769 := by
  decide +kernel
/-- Cell 11 at j = 2470: u = 1187 + 2470*4096 = 10118307, B = 5828144914, arrivals 150/131. -/
theorem cell11_arrivals :
    iter 150 5828144914 = 1 ∧ iter 131 52453304225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5828144914 ↔ P 52453304225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5828144914 ≠ iter k 52453304225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2470: u = 7331 + 2470*8192 = 20241571, B = 11659144978, arrivals 81/81. -/
theorem cell12_arrivals :
    iter 81 11659144978 = 1 ∧ iter 81 104932304801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11659144978 ↔ P 104932304801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 288857. -/
theorem cell12_meet : iter 47 11659144978 = iter 47 104932304801 := by
  decide +kernel
/-- Cell 13 at j = 2470: u = 3235 + 2470*16384 = 40471715, B = 23311707922, arrivals 117/282. -/
theorem cell13_arrivals :
    iter 117 23311707922 = 1 ∧ iter 282 209805371297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23311707922 ↔ P 209805371297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23311707922 ≠ iter k 209805371297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2470: u = 11427 + 2470*32768 = 80948387, B = 46626270994, arrivals 167/99. -/
theorem cell14_arrivals :
    iter 167 46626270994 = 1 ∧ iter 99 419636438945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46626270994 ↔ P 419636438945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 46626270994 = iter 166 419636438945 := by
  decide +kernel
/-- Cell 16 at j = 2470: u = 27811 + 2470*131072 = 323775651, B = 186494775058, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 186494775058 = 1 ∧ iter 155 1678452975521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186494775058 ↔ P 1678452975521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 155763479. -/
theorem cell16_meet : iter 34 186494775058 = iter 34 1678452975521 := by
  decide +kernel
/-- Cell 17 at j = 2470: u = 224419 + 2470*262144 = 647720099, B = 373086777106, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 373086777106 = 1 ∧ iter 202 3357780993953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373086777106 ↔ P 3357780993953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 373086777106 = iter 201 3357780993953 := by
  decide +kernel
/-- Cell 18 at j = 2470: u = 93347 + 2470*524288 = 1295084707, B = 745968791314, arrivals 149/157. -/
theorem cell18_arrivals :
    iter 149 745968791314 = 1 ∧ iter 157 6713719121825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745968791314 ↔ P 6713719121825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 745968791314 = iter 156 6713719121825 := by
  decide +kernel
/-- Cell 28 at j = 2470: u = 409824419 + 2470*452984832 = 1119282359459, B = 644706639048466, arrivals 227/208. -/
theorem cell28_arrivals :
    iter 227 644706639048466 = 1 ∧ iter 208 5802359751436193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644706639048466 ↔ P 5802359751436193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 644706639048466 ≠ iter k 5802359751436193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2470: [1, 7, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5691538 ≠ iter k 51223841 ∧
    iter k 364236562 ≠ iter k 3278129057 ∧
    iter k 5828144914 ≠ iter k 52453304225 ∧
    iter k 23311707922 ≠ iter k 209805371297 ∧
    iter k 644706639048466 ≠ iter k 5802359751436193 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2470
