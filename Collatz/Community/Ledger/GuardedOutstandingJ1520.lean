set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1520.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1520, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1520 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1520.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1520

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










/-- Cell 0 at j = 1520: u = 0 + 1520*2 = 3040, B = 1751122, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1751122 = 1 ∧ iter 124 15760097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1751122 ↔ P 15760097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 6248. -/
theorem cell0_meet : iter 43 1751122 = iter 43 15760097 := by
  decide +kernel
/-- Cell 1 at j = 1520: u = 1 + 1520*4 = 6081, B = 3502738, arrivals 144/125. -/
theorem cell1_arrivals :
    iter 144 3502738 = 1 ∧ iter 125 31524641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3502738 ↔ P 31524641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3502738 ≠ iter k 31524641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1520: u = 7 + 1520*8 = 12167, B = 7008274, arrivals 145/118. -/
theorem cell2_arrivals :
    iter 145 7008274 = 1 ∧ iter 118 63074465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7008274 ↔ P 63074465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7008274 ≠ iter k 63074465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1520: u = 11 + 1520*16 = 24331, B = 14014738, arrivals 81/192. -/
theorem cell3_arrivals :
    iter 81 14014738 = 1 ∧ iter 192 126132641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14014738 ↔ P 126132641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14014738 ≠ iter k 126132641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1520: u = 19 + 1520*32 = 48659, B = 28027666, arrivals 128/104. -/
theorem cell4_arrivals :
    iter 128 28027666 = 1 ∧ iter 104 252248993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28027666 ↔ P 252248993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 28027666 = iter 127 252248993 := by
  decide +kernel
/-- Cell 5 at j = 1520: u = 3 + 1520*64 = 97283, B = 56035090, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 56035090 = 1 ∧ iter 129 504315809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56035090 ↔ P 504315809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 4733300. -/
theorem cell5_meet : iter 21 56035090 = iter 21 504315809 := by
  decide +kernel
/-- Cell 6 at j = 1520: u = 99 + 1520*128 = 194659, B = 112123666, arrivals 84/214. -/
theorem cell6_arrivals :
    iter 84 112123666 = 1 ∧ iter 214 1009112993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112123666 ↔ P 1009112993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 213, value 2. -/
theorem cell6_meet : iter 213 112123666 = iter 213 1009112993 := by
  decide +kernel
/-- Cell 7 at j = 1520: u = 35 + 1520*256 = 389155, B = 224153362, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 224153362 = 1 ∧ iter 107 2017380257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224153362 ↔ P 2017380257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22440647. -/
theorem cell7_meet : iter 16 224153362 = iter 16 2017380257 := by
  decide +kernel
/-- Cell 8 at j = 1520: u = 419 + 1520*512 = 778659, B = 448507666, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 448507666 = 1 ∧ iter 132 4036568993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448507666 ↔ P 4036568993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 33676058. -/
theorem cell8_meet : iter 18 448507666 = iter 18 4036568993 := by
  decide +kernel
/-- Cell 9 at j = 1520: u = 675 + 1520*1024 = 1557155, B = 896921362, arrivals 217/217. -/
theorem cell9_arrivals :
    iter 217 896921362 = 1 ∧ iter 217 8072292257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896921362 ↔ P 8072292257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 80905331. -/
theorem cell9_meet : iter 32 896921362 = iter 32 8072292257 := by
  decide +kernel
/-- Cell 10 at j = 1520: u = 163 + 1520*2048 = 3113123, B = 1793158930, arrivals 110/161. -/
theorem cell10_arrivals :
    iter 110 1793158930 = 1 ∧ iter 161 16138430369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1793158930 ↔ P 16138430369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1793158930 ≠ iter k 16138430369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1520: u = 1187 + 1520*4096 = 6227107, B = 3586813714, arrivals 143/111. -/
theorem cell11_arrivals :
    iter 143 3586813714 = 1 ∧ iter 111 32281323425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3586813714 ↔ P 32281323425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3586813714 = iter 142 32281323425 := by
  decide +kernel
/-- Cell 12 at j = 1520: u = 7331 + 1520*8192 = 12459171, B = 7176482578, arrivals 155/212. -/
theorem cell12_arrivals :
    iter 155 7176482578 = 1 ∧ iter 212 64588343201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7176482578 ↔ P 64588343201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7176482578 ≠ iter k 64588343201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1520: u = 3235 + 1520*16384 = 24906915, B = 14346383122, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 14346383122 = 1 ∧ iter 148 129117448097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14346383122 ↔ P 129117448097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 10982. -/
theorem cell13_meet : iter 117 14346383122 = iter 117 129117448097 := by
  decide +kernel
/-- Cell 14 at j = 1520: u = 11427 + 1520*32768 = 49818787, B = 28695621394, arrivals 176/198. -/
theorem cell14_arrivals :
    iter 176 28695621394 = 1 ∧ iter 198 258260592545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28695621394 ↔ P 258260592545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 28695621394 = iter 197 258260592545 := by
  decide +kernel
/-- Cell 16 at j = 1520: u = 27811 + 1520*131072 = 199257251, B = 114772176658, arrivals 140/116. -/
theorem cell16_arrivals :
    iter 140 114772176658 = 1 ∧ iter 116 1032949589921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114772176658 ↔ P 1032949589921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 139, value 2. -/
theorem cell16_meet : iter 139 114772176658 = iter 139 1032949589921 := by
  decide +kernel
/-- Cell 17 at j = 1520: u = 224419 + 1520*262144 = 398683299, B = 229641580306, arrivals 133/133. -/
theorem cell17_arrivals :
    iter 133 229641580306 = 1 ∧ iter 133 2066774222753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229641580306 ↔ P 2066774222753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 66, value 1922339. -/
theorem cell17_meet : iter 66 229641580306 = iter 66 2066774222753 := by
  decide +kernel
/-- Cell 18 at j = 1520: u = 93347 + 1520*524288 = 797011107, B = 459078397714, arrivals 118/153. -/
theorem cell18_arrivals :
    iter 118 459078397714 = 1 ∧ iter 153 4131705579425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459078397714 ↔ P 4131705579425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 459078397714 ≠ iter k 4131705579425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1520: u = 409824419 + 1520*452984832 = 688946769059, B = 396833338978066, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 396833338978066 = 1 ∧ iter 158 3571500050802593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396833338978066 ↔ P 3571500050802593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 24634496. -/
theorem cell28_meet : iter 81 396833338978066 = iter 81 3571500050802593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1520: [1, 2, 3, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3502738 ≠ iter k 31524641 ∧
    iter k 7008274 ≠ iter k 63074465 ∧
    iter k 14014738 ≠ iter k 126132641 ∧
    iter k 1793158930 ≠ iter k 16138430369 ∧
    iter k 7176482578 ≠ iter k 64588343201 ∧
    iter k 459078397714 ≠ iter k 4131705579425 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1520
