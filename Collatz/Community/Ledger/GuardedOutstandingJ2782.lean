set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2782.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2782, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2782 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2782.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2782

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










/-- Cell 0 at j = 2782: u = 0 + 2782*2 = 5564, B = 3204946, arrivals 90/90. -/
theorem cell0_arrivals :
    iter 90 3204946 = 1 ∧ iter 90 28844513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3204946 ↔ P 28844513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 18, value 721928. -/
theorem cell0_meet : iter 18 3204946 = iter 18 28844513 := by
  decide +kernel
/-- Cell 1 at j = 2782: u = 1 + 2782*4 = 11129, B = 6410386, arrivals 194/67. -/
theorem cell1_arrivals :
    iter 194 6410386 = 1 ∧ iter 67 57693473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6410386 ↔ P 57693473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6410386 ≠ iter k 57693473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2782: u = 7 + 2782*8 = 22263, B = 12823570, arrivals 122/241. -/
theorem cell2_arrivals :
    iter 122 12823570 = 1 ∧ iter 241 115412129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12823570 ↔ P 115412129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12823570 ≠ iter k 115412129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2782: u = 11 + 2782*16 = 44523, B = 25645330, arrivals 123/101. -/
theorem cell3_arrivals :
    iter 123 25645330 = 1 ∧ iter 101 230807969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25645330 ↔ P 230807969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 25645330 = iter 122 230807969 := by
  decide +kernel
/-- Cell 4 at j = 2782: u = 19 + 2782*32 = 89043, B = 51288850, arrivals 94/308. -/
theorem cell4_arrivals :
    iter 94 51288850 = 1 ∧ iter 308 461599649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51288850 ↔ P 461599649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 307, value 2. -/
theorem cell4_meet : iter 307 51288850 = iter 307 461599649 := by
  decide +kernel
/-- Cell 5 at j = 2782: u = 3 + 2782*64 = 178051, B = 102557458, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 102557458 = 1 ∧ iter 125 923017121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102557458 ↔ P 923017121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 9745940. -/
theorem cell5_meet : iter 24 102557458 = iter 24 923017121 := by
  decide +kernel
/-- Cell 6 at j = 2782: u = 99 + 2782*128 = 356195, B = 205168402, arrivals 107/172. -/
theorem cell6_arrivals :
    iter 107 205168402 = 1 ∧ iter 172 1846515617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205168402 ↔ P 1846515617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 205168402 ≠ iter k 1846515617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2782: u = 35 + 2782*256 = 712227, B = 410242834, arrivals 135/127. -/
theorem cell7_arrivals :
    iter 135 410242834 = 1 ∧ iter 127 3692185505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410242834 ↔ P 3692185505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 410242834 = iter 134 3692185505 := by
  decide +kernel
/-- Cell 8 at j = 2782: u = 419 + 2782*512 = 1424803, B = 820686610, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 820686610 = 1 ∧ iter 128 7386179489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820686610 ↔ P 7386179489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 92431496. -/
theorem cell8_meet : iter 19 820686610 = iter 19 7386179489 := by
  decide +kernel
/-- Cell 9 at j = 2782: u = 675 + 2782*1024 = 2849443, B = 1641279250, arrivals 191/213. -/
theorem cell9_arrivals :
    iter 191 1641279250 = 1 ∧ iter 213 14771513249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1641279250 ↔ P 14771513249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 1641279250 = iter 212 14771513249 := by
  decide +kernel
/-- Cell 10 at j = 2782: u = 163 + 2782*2048 = 5697699, B = 3281874706, arrivals 138/130. -/
theorem cell10_arrivals :
    iter 138 3281874706 = 1 ∧ iter 130 29536872353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3281874706 ↔ P 29536872353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3281874706 = iter 137 29536872353 := by
  decide +kernel
/-- Cell 11 at j = 2782: u = 1187 + 2782*4096 = 11396259, B = 6564245266, arrivals 204/128. -/
theorem cell11_arrivals :
    iter 204 6564245266 = 1 ∧ iter 128 59078207393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6564245266 ↔ P 59078207393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6564245266 = iter 203 59078207393 := by
  decide +kernel
/-- Cell 12 at j = 2782: u = 7331 + 2782*8192 = 22797475, B = 13131345682, arrivals 167/167. -/
theorem cell12_arrivals :
    iter 167 13131345682 = 1 ∧ iter 167 118182111137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13131345682 ↔ P 118182111137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 43427. -/
theorem cell12_meet : iter 61 13131345682 = iter 61 118182111137 := by
  decide +kernel
/-- Cell 13 at j = 2782: u = 3235 + 2782*16384 = 45583523, B = 26256109330, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 26256109330 = 1 ∧ iter 133 236304983969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26256109330 ↔ P 236304983969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 116, value 497. -/
theorem cell13_meet : iter 116 26256109330 = iter 116 236304983969 := by
  decide +kernel
/-- Cell 14 at j = 2782: u = 11427 + 2782*32768 = 91172003, B = 52515073810, arrivals 150/164. -/
theorem cell14_arrivals :
    iter 150 52515073810 = 1 ∧ iter 164 472635664289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52515073810 ↔ P 472635664289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 52515073810 = iter 163 472635664289 := by
  decide +kernel
/-- Cell 16 at j = 2782: u = 27811 + 2782*131072 = 364670115, B = 210049986322, arrivals 293/293. -/
theorem cell16_arrivals :
    iter 293 210049986322 = 1 ∧ iter 293 1890449876897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210049986322 ↔ P 1890449876897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 333056513. -/
theorem cell16_meet : iter 41 210049986322 = iter 41 1890449876897 := by
  decide +kernel
/-- Cell 17 at j = 2782: u = 224419 + 2782*262144 = 729509027, B = 420197199634, arrivals 199/221. -/
theorem cell17_arrivals :
    iter 199 420197199634 = 1 ∧ iter 221 3781774796705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420197199634 ↔ P 3781774796705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 420197199634 = iter 220 3781774796705 := by
  decide +kernel
/-- Cell 18 at j = 2782: u = 93347 + 2782*524288 = 1458662563, B = 840189636370, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 840189636370 = 1 ∧ iter 138 7561706727329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840189636370 ↔ P 7561706727329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 66685700. -/
theorem cell18_meet : iter 58 840189636370 = iter 58 7561706727329 := by
  decide +kernel
/-- Cell 28 at j = 2782: u = 409824419 + 2782*452984832 = 1260613627043, B = 726113449176850, arrivals 338/338. -/
theorem cell28_arrivals :
    iter 338 726113449176850 = 1 ∧ iter 338 6535021042591649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726113449176850 ↔ P 6535021042591649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 492344036903. -/
theorem cell28_meet : iter 66 726113449176850 = iter 66 6535021042591649 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2782: [1, 2, 6]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6410386 ≠ iter k 57693473 ∧
    iter k 12823570 ≠ iter k 115412129 ∧
    iter k 205168402 ≠ iter k 1846515617 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k⟩

end GuardedOutstandingJ2782
