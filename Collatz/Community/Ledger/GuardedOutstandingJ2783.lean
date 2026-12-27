set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2783.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2783, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2783 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2783.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2783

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










/-- Cell 0 at j = 2783: u = 0 + 2783*2 = 5566, B = 3206098, arrivals 155/98. -/
theorem cell0_arrivals :
    iter 155 3206098 = 1 ∧ iter 98 28854881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3206098 ↔ P 28854881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3206098 ≠ iter k 28854881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2783: u = 1 + 2783*4 = 11133, B = 6412690, arrivals 183/156. -/
theorem cell1_arrivals :
    iter 183 6412690 = 1 ∧ iter 156 57714209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6412690 ↔ P 57714209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6412690 ≠ iter k 57714209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2783: u = 7 + 2783*8 = 22271, B = 12828178, arrivals 68/152. -/
theorem cell2_arrivals :
    iter 68 12828178 = 1 ∧ iter 152 115453601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12828178 ↔ P 115453601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 12828178 = iter 151 115453601 := by
  decide +kernel
/-- Cell 3 at j = 2783: u = 11 + 2783*16 = 44539, B = 25654546, arrivals 85/150. -/
theorem cell3_arrivals :
    iter 85 25654546 = 1 ∧ iter 150 230890913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25654546 ↔ P 230890913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25654546 ≠ iter k 230890913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2783: u = 19 + 2783*32 = 89075, B = 51307282, arrivals 59/197. -/
theorem cell4_arrivals :
    iter 59 51307282 = 1 ∧ iter 197 461765537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51307282 ↔ P 461765537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 51307282 = iter 196 461765537 := by
  decide +kernel
/-- Cell 5 at j = 2783: u = 3 + 2783*64 = 178115, B = 102594322, arrivals 125/160. -/
theorem cell5_arrivals :
    iter 125 102594322 = 1 ∧ iter 160 923348897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102594322 ↔ P 923348897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102594322 ≠ iter k 923348897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2783: u = 99 + 2783*128 = 356323, B = 205242130, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 205242130 = 1 ∧ iter 161 1847179169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205242130 ↔ P 1847179169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 6501323. -/
theorem cell6_meet : iter 24 205242130 = iter 24 1847179169 := by
  decide +kernel
/-- Cell 7 at j = 2783: u = 35 + 2783*256 = 712483, B = 410390290, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 410390290 = 1 ∧ iter 162 3693512609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410390290 ↔ P 3693512609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 92442080. -/
theorem cell7_meet : iter 18 410390290 = iter 18 3693512609 := by
  decide +kernel
/-- Cell 8 at j = 2783: u = 419 + 2783*512 = 1425315, B = 820981522, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 820981522 = 1 ∧ iter 144 7388833697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820981522 ↔ P 7388833697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 7314104. -/
theorem cell8_meet : iter 29 820981522 = iter 29 7388833697 := by
  decide +kernel
/-- Cell 9 at j = 2783: u = 675 + 2783*1024 = 2850467, B = 1641869074, arrivals 191/164. -/
theorem cell9_arrivals :
    iter 191 1641869074 = 1 ∧ iter 164 14776821665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1641869074 ↔ P 14776821665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1641869074 ≠ iter k 14776821665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2783: u = 163 + 2783*2048 = 5699747, B = 3283054354, arrivals 165/130. -/
theorem cell10_arrivals :
    iter 165 3283054354 = 1 ∧ iter 130 29547489185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3283054354 ↔ P 29547489185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3283054354 ≠ iter k 29547489185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2783: u = 1187 + 2783*4096 = 11400355, B = 6566604562, arrivals 93/161. -/
theorem cell11_arrivals :
    iter 93 6566604562 = 1 ∧ iter 161 59099441057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6566604562 ↔ P 59099441057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 6566604562 = iter 160 59099441057 := by
  decide +kernel
/-- Cell 12 at j = 2783: u = 7331 + 2783*8192 = 22805667, B = 13136064274, arrivals 78/178. -/
theorem cell12_arrivals :
    iter 78 13136064274 = 1 ∧ iter 178 118224578465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13136064274 ↔ P 118224578465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 13136064274 = iter 177 118224578465 := by
  decide +kernel
/-- Cell 13 at j = 2783: u = 3235 + 2783*16384 = 45599907, B = 26265546514, arrivals 133/195. -/
theorem cell13_arrivals :
    iter 133 26265546514 = 1 ∧ iter 195 236389918625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26265546514 ↔ P 236389918625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 26265546514 = iter 194 236389918625 := by
  decide +kernel
/-- Cell 14 at j = 2783: u = 11427 + 2783*32768 = 91204771, B = 52533948178, arrivals 272/261. -/
theorem cell14_arrivals :
    iter 272 52533948178 = 1 ∧ iter 261 472805533601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52533948178 ↔ P 472805533601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52533948178 ≠ iter k 472805533601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2783: u = 27811 + 2783*131072 = 364801187, B = 210125483794, arrivals 171/136. -/
theorem cell16_arrivals :
    iter 171 210125483794 = 1 ∧ iter 136 1891129354145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210125483794 ↔ P 1891129354145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 210125483794 ≠ iter k 1891129354145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2783: u = 224419 + 2783*262144 = 729771171, B = 420348194578, arrivals 210/183. -/
theorem cell17_arrivals :
    iter 210 420348194578 = 1 ∧ iter 183 3783133751201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420348194578 ↔ P 3783133751201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 420348194578 ≠ iter k 3783133751201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2783: u = 93347 + 2783*524288 = 1459186851, B = 840491626258, arrivals 200/222. -/
theorem cell18_arrivals :
    iter 200 840491626258 = 1 ∧ iter 222 7564424636321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840491626258 ↔ P 7564424636321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 840491626258 = iter 221 7564424636321 := by
  decide +kernel
/-- Cell 28 at j = 2783: u = 409824419 + 2783*452984832 = 1261066611875, B = 726374368440082, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 726374368440082 = 1 ∧ iter 273 6537369315960737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726374368440082 ↔ P 6537369315960737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 20245491821. -/
theorem cell28_meet : iter 50 726374368440082 = iter 50 6537369315960737 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2783: [0, 1, 3, 5, 9, 10, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3206098 ≠ iter k 28854881 ∧
    iter k 6412690 ≠ iter k 57714209 ∧
    iter k 25654546 ≠ iter k 230890913 ∧
    iter k 102594322 ≠ iter k 923348897 ∧
    iter k 1641869074 ≠ iter k 14776821665 ∧
    iter k 3283054354 ≠ iter k 29547489185 ∧
    iter k 52533948178 ≠ iter k 472805533601 ∧
    iter k 210125483794 ≠ iter k 1891129354145 ∧
    iter k 420348194578 ≠ iter k 3783133751201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2783
