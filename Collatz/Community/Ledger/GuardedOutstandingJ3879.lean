set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3879.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3879, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3879 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3879.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3879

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










/-- Cell 0 at j = 3879: u = 0 + 3879*2 = 7758, B = 4468690, arrivals 165/195. -/
theorem cell0_arrivals :
    iter 165 4468690 = 1 ∧ iter 195 40218209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4468690 ↔ P 40218209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4468690 = iter 194 40218209 := by
  decide +kernel
/-- Cell 1 at j = 3879: u = 1 + 3879*4 = 15517, B = 8937874, arrivals 139/185. -/
theorem cell1_arrivals :
    iter 139 8937874 = 1 ∧ iter 185 80440865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8937874 ↔ P 80440865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 8937874 = iter 184 80440865 := by
  decide +kernel
/-- Cell 2 at j = 3879: u = 7 + 3879*8 = 31039, B = 17878546, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 17878546 = 1 ∧ iter 121 160906913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17878546 ↔ P 160906913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 604766. -/
theorem cell2_meet : iter 35 17878546 = iter 35 160906913 := by
  decide +kernel
/-- Cell 3 at j = 3879: u = 11 + 3879*16 = 62075, B = 35755282, arrivals 168/95. -/
theorem cell3_arrivals :
    iter 168 35755282 = 1 ∧ iter 95 321797537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35755282 ↔ P 321797537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35755282 ≠ iter k 321797537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3879: u = 19 + 3879*32 = 124147, B = 71508754, arrivals 123/161. -/
theorem cell4_arrivals :
    iter 123 71508754 = 1 ∧ iter 161 643578785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71508754 ↔ P 643578785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 71508754 = iter 160 643578785 := by
  decide +kernel
/-- Cell 5 at j = 3879: u = 3 + 3879*64 = 248259, B = 142997266, arrivals 197/170. -/
theorem cell5_arrivals :
    iter 197 142997266 = 1 ∧ iter 170 1286975393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142997266 ↔ P 1286975393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142997266 ≠ iter k 1286975393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3879: u = 99 + 3879*128 = 496611, B = 286048018, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 286048018 = 1 ∧ iter 163 2574432161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286048018 ↔ P 2574432161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 1460. -/
theorem cell6_meet : iter 100 286048018 = iter 100 2574432161 := by
  decide +kernel
/-- Cell 7 at j = 3879: u = 35 + 3879*256 = 993059, B = 572002066, arrivals 191/145. -/
theorem cell7_arrivals :
    iter 191 572002066 = 1 ∧ iter 145 5148018593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572002066 ↔ P 5148018593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 572002066 = iter 190 5148018593 := by
  decide +kernel
/-- Cell 8 at j = 3879: u = 419 + 3879*512 = 1986467, B = 1144205074, arrivals 154/249. -/
theorem cell8_arrivals :
    iter 154 1144205074 = 1 ∧ iter 249 10297845665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144205074 ↔ P 10297845665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1144205074 ≠ iter k 10297845665 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3879: u = 675 + 3879*1024 = 3972771, B = 2288316178, arrivals 101/193. -/
theorem cell9_arrivals :
    iter 101 2288316178 = 1 ∧ iter 193 20594845601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2288316178 ↔ P 20594845601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2288316178 = iter 192 20594845601 := by
  decide +kernel
/-- Cell 10 at j = 3879: u = 163 + 3879*2048 = 7944355, B = 4575948562, arrivals 91/175. -/
theorem cell10_arrivals :
    iter 91 4575948562 = 1 ∧ iter 175 41183537057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4575948562 ↔ P 41183537057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4575948562 = iter 174 41183537057 := by
  decide +kernel
/-- Cell 11 at j = 3879: u = 1187 + 3879*4096 = 15889571, B = 9152392978, arrivals 122/206. -/
theorem cell11_arrivals :
    iter 122 9152392978 = 1 ∧ iter 206 82371536801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9152392978 ↔ P 82371536801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 205, value 2. -/
theorem cell11_meet : iter 205 9152392978 = iter 205 82371536801 := by
  decide +kernel
/-- Cell 12 at j = 3879: u = 7331 + 3879*8192 = 31784099, B = 18307641106, arrivals 93/158. -/
theorem cell12_arrivals :
    iter 93 18307641106 = 1 ∧ iter 158 164768769953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18307641106 ↔ P 164768769953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18307641106 ≠ iter k 164768769953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3879: u = 3235 + 3879*16384 = 63556771, B = 36608700178, arrivals 197/140. -/
theorem cell13_arrivals :
    iter 197 36608700178 = 1 ∧ iter 140 329478301601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36608700178 ↔ P 329478301601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36608700178 ≠ iter k 329478301601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3879: u = 11427 + 3879*32768 = 127118499, B = 73220255506, arrivals 179/206. -/
theorem cell14_arrivals :
    iter 179 73220255506 = 1 ∧ iter 206 658982299553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73220255506 ↔ P 658982299553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73220255506 ≠ iter k 658982299553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3879: u = 27811 + 3879*131072 = 508456099, B = 292870713106, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 292870713106 = 1 ∧ iter 173 2635836417953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292870713106 ↔ P 2635836417953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 434862929. -/
theorem cell16_meet : iter 30 292870713106 = iter 30 2635836417953 := by
  decide +kernel
/-- Cell 17 at j = 3879: u = 224419 + 3879*262144 = 1017080995, B = 585838653202, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 585838653202 = 1 ∧ iter 182 5272547878817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585838653202 ↔ P 5272547878817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 71, value 4137815. -/
theorem cell17_meet : iter 71 585838653202 = iter 71 5272547878817 := by
  decide +kernel
/-- Cell 18 at j = 3879: u = 93347 + 3879*524288 = 2033806499, B = 1171472543506, arrivals 194/202. -/
theorem cell18_arrivals :
    iter 194 1171472543506 = 1 ∧ iter 202 10543252891553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171472543506 ↔ P 10543252891553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1171472543506 = iter 201 10543252891553 := by
  decide +kernel
/-- Cell 28 at j = 3879: u = 409824419 + 3879*452984832 = 1757537987747, B = 1012341880942354, arrivals 291/291. -/
theorem cell28_arrivals :
    iter 291 1012341880942354 = 1 ∧ iter 291 9111076928481185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012341880942354 ↔ P 9111076928481185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 56431945181. -/
theorem cell28_meet : iter 49 1012341880942354 = iter 49 9111076928481185 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3879: [3, 5, 8, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35755282 ≠ iter k 321797537 ∧
    iter k 142997266 ≠ iter k 1286975393 ∧
    iter k 1144205074 ≠ iter k 10297845665 ∧
    iter k 18307641106 ≠ iter k 164768769953 ∧
    iter k 36608700178 ≠ iter k 329478301601 ∧
    iter k 73220255506 ≠ iter k 658982299553 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3879
