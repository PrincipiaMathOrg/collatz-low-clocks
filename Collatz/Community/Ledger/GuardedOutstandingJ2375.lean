set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2375.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2375, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2375 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2375.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2375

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










/-- Cell 0 at j = 2375: u = 0 + 2375*2 = 4750, B = 2736082, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2736082 = 1 ∧ iter 93 24624737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2736082 ↔ P 24624737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 17354. -/
theorem cell0_meet : iter 39 2736082 = iter 39 24624737 := by
  decide +kernel
/-- Cell 1 at j = 2375: u = 1 + 2375*4 = 9501, B = 5472658, arrivals 105/216. -/
theorem cell1_arrivals :
    iter 105 5472658 = 1 ∧ iter 216 49253921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5472658 ↔ P 49253921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5472658 ≠ iter k 49253921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2375: u = 7 + 2375*8 = 19007, B = 10948114, arrivals 217/217. -/
theorem cell2_arrivals :
    iter 217 10948114 = 1 ∧ iter 217 98533025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10948114 ↔ P 98533025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 292610. -/
theorem cell2_meet : iter 29 10948114 = iter 29 98533025 := by
  decide +kernel
/-- Cell 3 at j = 2375: u = 11 + 2375*16 = 38011, B = 21894418, arrivals 69/115. -/
theorem cell3_arrivals :
    iter 69 21894418 = 1 ∧ iter 115 197049761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21894418 ↔ P 197049761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 21894418 = iter 114 197049761 := by
  decide +kernel
/-- Cell 4 at j = 2375: u = 19 + 2375*32 = 76019, B = 43787026, arrivals 89/219. -/
theorem cell4_arrivals :
    iter 89 43787026 = 1 ∧ iter 219 394083233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43787026 ↔ P 394083233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 218, value 2. -/
theorem cell4_meet : iter 218 43787026 = iter 218 394083233 := by
  decide +kernel
/-- Cell 5 at j = 2375: u = 3 + 2375*64 = 152003, B = 87553810, arrivals 155/82. -/
theorem cell5_arrivals :
    iter 155 87553810 = 1 ∧ iter 82 787984289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87553810 ↔ P 787984289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 87553810 ≠ iter k 787984289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2375: u = 99 + 2375*128 = 304099, B = 175161106, arrivals 132/221. -/
theorem cell6_arrivals :
    iter 132 175161106 = 1 ∧ iter 221 1576449953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175161106 ↔ P 1576449953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 175161106 ≠ iter k 1576449953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2375: u = 35 + 2375*256 = 608035, B = 350228242, arrivals 119/130. -/
theorem cell7_arrivals :
    iter 119 350228242 = 1 ∧ iter 130 3152054177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350228242 ↔ P 3152054177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 350228242 ≠ iter k 3152054177 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2375: u = 419 + 2375*512 = 1216419, B = 700657426, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 700657426 = 1 ∧ iter 158 6305916833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700657426 ↔ P 6305916833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 12359. -/
theorem cell8_meet : iter 57 700657426 = iter 57 6305916833 := by
  decide +kernel
/-- Cell 9 at j = 2375: u = 675 + 2375*1024 = 2432675, B = 1401220882, arrivals 135/186. -/
theorem cell9_arrivals :
    iter 135 1401220882 = 1 ∧ iter 186 12610987937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1401220882 ↔ P 12610987937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1401220882 ≠ iter k 12610987937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2375: u = 163 + 2375*2048 = 4864163, B = 2801757970, arrivals 225/168. -/
theorem cell10_arrivals :
    iter 225 2801757970 = 1 ∧ iter 168 25215821729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2801757970 ↔ P 25215821729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2801757970 ≠ iter k 25215821729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2375: u = 1187 + 2375*4096 = 9729187, B = 5604011794, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 5604011794 = 1 ∧ iter 161 50436106145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5604011794 ↔ P 50436106145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 11847674. -/
theorem cell11_meet : iter 39 5604011794 = iter 39 50436106145 := by
  decide +kernel
/-- Cell 12 at j = 2375: u = 7331 + 2375*8192 = 19463331, B = 11210878738, arrivals 227/138. -/
theorem cell12_arrivals :
    iter 227 11210878738 = 1 ∧ iter 138 100897908641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11210878738 ↔ P 100897908641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11210878738 ≠ iter k 100897908641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2375: u = 3235 + 2375*16384 = 38915235, B = 22415175442, arrivals 136/125. -/
theorem cell13_arrivals :
    iter 136 22415175442 = 1 ∧ iter 125 201736578977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22415175442 ↔ P 201736578977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22415175442 ≠ iter k 201736578977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2375: u = 11427 + 2375*32768 = 77835427, B = 44833206034, arrivals 99/99. -/
theorem cell14_arrivals :
    iter 99 44833206034 = 1 ∧ iter 99 403498854305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44833206034 ↔ P 403498854305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 1856. -/
theorem cell14_meet : iter 80 44833206034 = iter 80 403498854305 := by
  decide +kernel
/-- Cell 16 at j = 2375: u = 27811 + 2375*131072 = 311323811, B = 179322515218, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 179322515218 = 1 ∧ iter 131 1613902636961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179322515218 ↔ P 1613902636961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 1439445188. -/
theorem cell16_meet : iter 45 179322515218 = iter 45 1613902636961 := by
  decide +kernel
/-- Cell 17 at j = 2375: u = 224419 + 2375*262144 = 622816419, B = 358742257426, arrivals 143/129. -/
theorem cell17_arrivals :
    iter 143 358742257426 = 1 ∧ iter 129 3228680316833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358742257426 ↔ P 3228680316833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 358742257426 = iter 142 3228680316833 := by
  decide +kernel
/-- Cell 18 at j = 2375: u = 93347 + 2375*524288 = 1245277347, B = 717279751954, arrivals 271/160. -/
theorem cell18_arrivals :
    iter 271 717279751954 = 1 ∧ iter 160 6455517767585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717279751954 ↔ P 6455517767585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 717279751954 ≠ iter k 6455517767585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2375: u = 409824419 + 2375*452984832 = 1076248800419, B = 619919309041426, arrivals 219/165. -/
theorem cell28_arrivals :
    iter 219 619919309041426 = 1 ∧ iter 165 5579273781372833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619919309041426 ↔ P 5579273781372833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 2. -/
theorem cell28_meet : iter 218 619919309041426 = iter 218 5579273781372833 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2375: [1, 5, 6, 7, 9, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5472658 ≠ iter k 49253921 ∧
    iter k 87553810 ≠ iter k 787984289 ∧
    iter k 175161106 ≠ iter k 1576449953 ∧
    iter k 350228242 ≠ iter k 3152054177 ∧
    iter k 1401220882 ≠ iter k 12610987937 ∧
    iter k 2801757970 ≠ iter k 25215821729 ∧
    iter k 11210878738 ≠ iter k 100897908641 ∧
    iter k 22415175442 ≠ iter k 201736578977 ∧
    iter k 717279751954 ≠ iter k 6455517767585 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2375
