set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3917.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3917, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3917 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3917.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3917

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










/-- Cell 0 at j = 3917: u = 0 + 3917*2 = 7834, B = 4512466, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 4512466 = 1 ∧ iter 108 40612193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4512466 ↔ P 40612193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 173. -/
theorem cell0_meet : iter 86 4512466 = iter 86 40612193 := by
  decide +kernel
/-- Cell 1 at j = 3917: u = 1 + 3917*4 = 15669, B = 9025426, arrivals 77/177. -/
theorem cell1_arrivals :
    iter 77 9025426 = 1 ∧ iter 177 81228833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9025426 ↔ P 81228833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 9025426 = iter 176 81228833 := by
  decide +kernel
/-- Cell 2 at j = 3917: u = 7 + 3917*8 = 31343, B = 18053650, arrivals 110/102. -/
theorem cell2_arrivals :
    iter 110 18053650 = 1 ∧ iter 102 162482849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18053650 ↔ P 162482849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18053650 = iter 109 162482849 := by
  decide +kernel
/-- Cell 3 at j = 3917: u = 11 + 3917*16 = 62683, B = 36105490, arrivals 111/95. -/
theorem cell3_arrivals :
    iter 111 36105490 = 1 ∧ iter 95 324949409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36105490 ↔ P 324949409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 36105490 = iter 110 324949409 := by
  decide +kernel
/-- Cell 4 at j = 3917: u = 19 + 3917*32 = 125363, B = 72209170, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 72209170 = 1 ∧ iter 112 649882529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72209170 ↔ P 649882529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 2171171. -/
theorem cell4_meet : iter 32 72209170 = iter 32 649882529 := by
  decide +kernel
/-- Cell 5 at j = 3917: u = 3 + 3917*64 = 250691, B = 144398098, arrivals 178/113. -/
theorem cell5_arrivals :
    iter 178 144398098 = 1 ∧ iter 113 1299582881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144398098 ↔ P 1299582881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144398098 ≠ iter k 1299582881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3917: u = 99 + 3917*128 = 501475, B = 288849682, arrivals 114/198. -/
theorem cell6_arrivals :
    iter 114 288849682 = 1 ∧ iter 198 2599647137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288849682 ↔ P 2599647137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 288849682 = iter 197 2599647137 := by
  decide +kernel
/-- Cell 7 at j = 3917: u = 35 + 3917*256 = 1002787, B = 577605394, arrivals 256/153. -/
theorem cell7_arrivals :
    iter 256 577605394 = 1 ∧ iter 153 5198448545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577605394 ↔ P 5198448545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 577605394 ≠ iter k 5198448545 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3917: u = 419 + 3917*512 = 2005923, B = 1155411730, arrivals 108/257. -/
theorem cell8_arrivals :
    iter 108 1155411730 = 1 ∧ iter 257 10398705569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155411730 ↔ P 10398705569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1155411730 ≠ iter k 10398705569 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3917: u = 675 + 3917*1024 = 4011683, B = 2310729490, arrivals 155/139. -/
theorem cell9_arrivals :
    iter 155 2310729490 = 1 ∧ iter 139 20796565409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2310729490 ↔ P 20796565409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2310729490 = iter 154 20796565409 := by
  decide +kernel
/-- Cell 10 at j = 3917: u = 163 + 3917*2048 = 8022179, B = 4620775186, arrivals 186/156. -/
theorem cell10_arrivals :
    iter 186 4620775186 = 1 ∧ iter 156 41586976673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4620775186 ↔ P 41586976673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4620775186 = iter 185 41586976673 := by
  decide +kernel
/-- Cell 11 at j = 3917: u = 1187 + 3917*4096 = 16045219, B = 9242046226, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9242046226 = 1 ∧ iter 157 83178416033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9242046226 ↔ P 83178416033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 38. -/
theorem cell11_meet : iter 142 9242046226 = iter 142 83178416033 := by
  decide +kernel
/-- Cell 12 at j = 3917: u = 7331 + 3917*8192 = 32095395, B = 18486947602, arrivals 112/142. -/
theorem cell12_arrivals :
    iter 112 18486947602 = 1 ∧ iter 142 166382528417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18486947602 ↔ P 166382528417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 18486947602 = iter 141 166382528417 := by
  decide +kernel
/-- Cell 13 at j = 3917: u = 3235 + 3917*16384 = 64179363, B = 36967313170, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 36967313170 = 1 ∧ iter 178 332705818529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36967313170 ↔ P 332705818529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 69707. -/
theorem cell13_meet : iter 84 36967313170 = iter 84 332705818529 := by
  decide +kernel
/-- Cell 14 at j = 3917: u = 11427 + 3917*32768 = 128363683, B = 73937481490, arrivals 190/141. -/
theorem cell14_arrivals :
    iter 190 73937481490 = 1 ∧ iter 141 665437333409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73937481490 ↔ P 665437333409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73937481490 ≠ iter k 665437333409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3917: u = 27811 + 3917*131072 = 513436835, B = 295739617042, arrivals 92/92. -/
theorem cell16_arrivals :
    iter 92 295739617042 = 1 ∧ iter 92 2661656553377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295739617042 ↔ P 2661656553377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 104205890. -/
theorem cell16_meet : iter 40 295739617042 = iter 40 2661656553377 := by
  decide +kernel
/-- Cell 17 at j = 3917: u = 224419 + 3917*262144 = 1027042467, B = 591576461074, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 591576461074 = 1 ∧ iter 125 5324188149665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591576461074 ↔ P 5324188149665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 2089172. -/
theorem cell17_meet : iter 72 591576461074 = iter 72 5324188149665 := by
  decide +kernel
/-- Cell 18 at j = 3917: u = 93347 + 3917*524288 = 2053729443, B = 1182948159250, arrivals 148/221. -/
theorem cell18_arrivals :
    iter 148 1182948159250 = 1 ∧ iter 221 10646533433249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182948159250 ↔ P 10646533433249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1182948159250 ≠ iter k 10646533433249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3917: u = 409824419 + 3917*452984832 = 1774751411363, B = 1022256812945170, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1022256812945170 = 1 ∧ iter 207 9200311316506529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022256812945170 ↔ P 9200311316506529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 50140712. -/
theorem cell28_meet : iter 75 1022256812945170 = iter 75 9200311316506529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3917: [5, 7, 8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 144398098 ≠ iter k 1299582881 ∧
    iter k 577605394 ≠ iter k 5198448545 ∧
    iter k 1155411730 ≠ iter k 10398705569 ∧
    iter k 73937481490 ≠ iter k 665437333409 ∧
    iter k 1182948159250 ≠ iter k 10646533433249 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3917
