set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3809.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3809, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3809 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3809.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3809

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










/-- Cell 0 at j = 3809: u = 0 + 3809*2 = 7618, B = 4388050, arrivals 100/81. -/
theorem cell0_arrivals :
    iter 100 4388050 = 1 ∧ iter 81 39492449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4388050 ↔ P 39492449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4388050 ≠ iter k 39492449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3809: u = 1 + 3809*4 = 15237, B = 8776594, arrivals 63/147. -/
theorem cell1_arrivals :
    iter 63 8776594 = 1 ∧ iter 147 78989345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8776594 ↔ P 78989345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 8776594 = iter 146 78989345 := by
  decide +kernel
/-- Cell 2 at j = 3809: u = 7 + 3809*8 = 30479, B = 17555986, arrivals 67/205. -/
theorem cell2_arrivals :
    iter 67 17555986 = 1 ∧ iter 205 158003873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17555986 ↔ P 158003873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 17555986 = iter 204 158003873 := by
  decide +kernel
/-- Cell 3 at j = 3809: u = 11 + 3809*16 = 60955, B = 35110162, arrivals 103/133. -/
theorem cell3_arrivals :
    iter 103 35110162 = 1 ∧ iter 133 315991457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35110162 ↔ P 315991457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 35110162 = iter 132 315991457 := by
  decide +kernel
/-- Cell 4 at j = 3809: u = 19 + 3809*32 = 121907, B = 70218514, arrivals 226/150. -/
theorem cell4_arrivals :
    iter 226 70218514 = 1 ∧ iter 150 631966625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70218514 ↔ P 631966625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 225, value 2. -/
theorem cell4_meet : iter 225 70218514 = iter 225 631966625 := by
  decide +kernel
/-- Cell 5 at j = 3809: u = 3 + 3809*64 = 243779, B = 140416786, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 140416786 = 1 ∧ iter 119 1263751073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140416786 ↔ P 1263751073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 187859. -/
theorem cell5_meet : iter 46 140416786 = iter 46 1263751073 := by
  decide +kernel
/-- Cell 6 at j = 3809: u = 99 + 3809*128 = 487651, B = 280887058, arrivals 136/171. -/
theorem cell6_arrivals :
    iter 136 280887058 = 1 ∧ iter 171 2527983521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280887058 ↔ P 2527983521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 280887058 ≠ iter k 2527983521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3809: u = 35 + 3809*256 = 975139, B = 561680146, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 561680146 = 1 ∧ iter 153 5055121313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561680146 ↔ P 5055121313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 84347156. -/
theorem cell7_meet : iter 17 561680146 = iter 17 5055121313 := by
  decide +kernel
/-- Cell 8 at j = 3809: u = 419 + 3809*512 = 1950627, B = 1123561234, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1123561234 = 1 ∧ iter 211 10112051105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123561234 ↔ P 10112051105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 7507334. -/
theorem cell8_meet : iter 31 1123561234 = iter 31 10112051105 := by
  decide +kernel
/-- Cell 9 at j = 3809: u = 675 + 3809*1024 = 3901091, B = 2247028498, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2247028498 = 1 ∧ iter 123 20223256481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2247028498 ↔ P 20223256481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 142355333. -/
theorem cell9_meet : iter 23 2247028498 = iter 23 20223256481 := by
  decide +kernel
/-- Cell 10 at j = 3809: u = 163 + 3809*2048 = 7800995, B = 4493373202, arrivals 91/232. -/
theorem cell10_arrivals :
    iter 91 4493373202 = 1 ∧ iter 232 40440358817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4493373202 ↔ P 40440358817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4493373202 ≠ iter k 40440358817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3809: u = 1187 + 3809*4096 = 15602851, B = 8987242258, arrivals 111/125. -/
theorem cell11_arrivals :
    iter 111 8987242258 = 1 ∧ iter 125 80885180321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8987242258 ↔ P 80885180321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 2. -/
theorem cell11_meet : iter 124 8987242258 = iter 124 80885180321 := by
  decide +kernel
/-- Cell 12 at j = 3809: u = 7331 + 3809*8192 = 31210659, B = 17977339666, arrivals 126/223. -/
theorem cell12_arrivals :
    iter 126 17977339666 = 1 ∧ iter 223 161796056993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17977339666 ↔ P 161796056993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17977339666 ≠ iter k 161796056993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3809: u = 3235 + 3809*16384 = 62409891, B = 35948097298, arrivals 189/127. -/
theorem cell13_arrivals :
    iter 189 35948097298 = 1 ∧ iter 127 323532875681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35948097298 ↔ P 323532875681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 35948097298 = iter 188 323532875681 := by
  decide +kernel
/-- Cell 14 at j = 3809: u = 11427 + 3809*32768 = 124824739, B = 71899049746, arrivals 190/236. -/
theorem cell14_arrivals :
    iter 190 71899049746 = 1 ∧ iter 236 647091447713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71899049746 ↔ P 647091447713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 71899049746 = iter 235 647091447713 := by
  decide +kernel
/-- Cell 16 at j = 3809: u = 27811 + 3809*131072 = 499281059, B = 287585890066, arrivals 162/130. -/
theorem cell16_arrivals :
    iter 162 287585890066 = 1 ∧ iter 130 2588273010593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287585890066 ↔ P 2588273010593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 287585890066 = iter 161 2588273010593 := by
  decide +kernel
/-- Cell 17 at j = 3809: u = 224419 + 3809*262144 = 998730915, B = 575269007122, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 575269007122 = 1 ∧ iter 220 5177421064097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575269007122 ↔ P 5177421064097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 99, value 72398. -/
theorem cell17_meet : iter 99 575269007122 = iter 99 5177421064097 := by
  decide +kernel
/-- Cell 18 at j = 3809: u = 93347 + 3809*524288 = 1997106339, B = 1150333251346, arrivals 99/194. -/
theorem cell18_arrivals :
    iter 99 1150333251346 = 1 ∧ iter 194 10352999262113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150333251346 ↔ P 10352999262113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1150333251346 ≠ iter k 10352999262113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3809: u = 409824419 + 3809*452984832 = 1725829049507, B = 994077532516114, arrivals 245/253. -/
theorem cell28_arrivals :
    iter 245 994077532516114 = 1 ∧ iter 253 8946697792645025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994077532516114 ↔ P 8946697792645025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 994077532516114 = iter 252 8946697792645025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3809: [0, 6, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4388050 ≠ iter k 39492449 ∧
    iter k 280887058 ≠ iter k 2527983521 ∧
    iter k 4493373202 ≠ iter k 40440358817 ∧
    iter k 17977339666 ≠ iter k 161796056993 ∧
    iter k 1150333251346 ≠ iter k 10352999262113 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3809
