set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 413.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 413, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 413 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 413.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ413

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










/-- Cell 0 at j = 413: u = 0 + 413*2 = 826, B = 475858, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 475858 = 1 ∧ iter 111 4282721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475858 ↔ P 4282721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 11306. -/
theorem cell0_meet : iter 26 475858 = iter 26 4282721 := by
  decide +kernel
/-- Cell 1 at j = 413: u = 1 + 413*4 = 1653, B = 952210, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 952210 = 1 ∧ iter 85 8569889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952210 ↔ P 8569889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 911. -/
theorem cell1_meet : iter 56 952210 = iter 56 8569889 := by
  decide +kernel
/-- Cell 2 at j = 413: u = 7 + 413*8 = 3311, B = 1907218, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 1907218 = 1 ∧ iter 102 17164961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1907218 ↔ P 17164961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 40826. -/
theorem cell2_meet : iter 42 1907218 = iter 42 17164961 := by
  decide +kernel
/-- Cell 3 at j = 413: u = 11 + 413*16 = 6619, B = 3812626, arrivals 160/141. -/
theorem cell3_arrivals :
    iter 160 3812626 = 1 ∧ iter 141 34313633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3812626 ↔ P 34313633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3812626 ≠ iter k 34313633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 413: u = 19 + 413*32 = 13235, B = 7623442, arrivals 77/123. -/
theorem cell4_arrivals :
    iter 77 7623442 = 1 ∧ iter 123 68610977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7623442 ↔ P 68610977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 7623442 = iter 122 68610977 := by
  decide +kernel
/-- Cell 5 at j = 413: u = 3 + 413*64 = 26435, B = 15226642, arrivals 181/89. -/
theorem cell5_arrivals :
    iter 181 15226642 = 1 ∧ iter 89 137039777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15226642 ↔ P 137039777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 15226642 = iter 180 137039777 := by
  decide +kernel
/-- Cell 6 at j = 413: u = 99 + 413*128 = 52963, B = 30506770, arrivals 144/163. -/
theorem cell6_arrivals :
    iter 144 30506770 = 1 ∧ iter 163 274560929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30506770 ↔ P 274560929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 30506770 ≠ iter k 274560929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 413: u = 35 + 413*256 = 105763, B = 60919570, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 60919570 = 1 ∧ iter 91 548276129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60919570 ↔ P 548276129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 64397. -/
theorem cell7_meet : iter 40 60919570 = iter 40 548276129 := by
  decide +kernel
/-- Cell 8 at j = 413: u = 419 + 413*512 = 211875, B = 122040082, arrivals 165/203. -/
theorem cell8_arrivals :
    iter 165 122040082 = 1 ∧ iter 203 1098360737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122040082 ↔ P 1098360737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 122040082 = iter 202 1098360737 := by
  decide +kernel
/-- Cell 9 at j = 413: u = 675 + 413*1024 = 423587, B = 243986194, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 243986194 = 1 ∧ iter 109 2195875745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243986194 ↔ P 2195875745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 57314. -/
theorem cell9_meet : iter 39 243986194 = iter 39 2195875745 := by
  decide +kernel
/-- Cell 10 at j = 413: u = 163 + 413*2048 = 845987, B = 487288594, arrivals 94/178. -/
theorem cell10_arrivals :
    iter 94 487288594 = 1 ∧ iter 178 4385597345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487288594 ↔ P 4385597345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 487288594 = iter 177 4385597345 := by
  decide +kernel
/-- Cell 11 at j = 413: u = 1187 + 413*4096 = 1692835, B = 975073042, arrivals 252/206. -/
theorem cell11_arrivals :
    iter 252 975073042 = 1 ∧ iter 206 8775657377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975073042 ↔ P 8775657377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 975073042 = iter 251 8775657377 := by
  decide +kernel
/-- Cell 12 at j = 413: u = 7331 + 413*8192 = 3390627, B = 1953001234, arrivals 112/161. -/
theorem cell12_arrivals :
    iter 112 1953001234 = 1 ∧ iter 161 17577011105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1953001234 ↔ P 17577011105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1953001234 ≠ iter k 17577011105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 413: u = 3235 + 413*16384 = 6769827, B = 3899420434, arrivals 178/113. -/
theorem cell13_arrivals :
    iter 178 3899420434 = 1 ∧ iter 113 35094783905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3899420434 ↔ P 35094783905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3899420434 ≠ iter k 35094783905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 413: u = 11427 + 413*32768 = 13544611, B = 7801696018, arrivals 82/209. -/
theorem cell14_arrivals :
    iter 82 7801696018 = 1 ∧ iter 209 70215264161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7801696018 ↔ P 70215264161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7801696018 ≠ iter k 70215264161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 413: u = 27811 + 413*131072 = 54160547, B = 31196475154, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 31196475154 = 1 ∧ iter 192 280768276385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31196475154 ↔ P 280768276385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 928523. -/
theorem cell16_meet : iter 61 31196475154 = iter 61 280768276385 := by
  decide +kernel
/-- Cell 17 at j = 413: u = 224419 + 413*262144 = 108489891, B = 62490177298, arrivals 101/258. -/
theorem cell17_arrivals :
    iter 101 62490177298 = 1 ∧ iter 258 562411595681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62490177298 ↔ P 562411595681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 62490177298 ≠ iter k 562411595681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 413: u = 93347 + 413*524288 = 216624291, B = 124775591698, arrivals 86/175. -/
theorem cell18_arrivals :
    iter 86 124775591698 = 1 ∧ iter 175 1122980325281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124775591698 ↔ P 1122980325281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 124775591698 ≠ iter k 1122980325281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 413: u = 409824419 + 413*452984832 = 187492560035, B = 107995714580242, arrivals 164/237. -/
theorem cell28_arrivals :
    iter 164 107995714580242 = 1 ∧ iter 237 971961431222177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107995714580242 ↔ P 971961431222177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 107995714580242 ≠ iter k 971961431222177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 413: [3, 6, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3812626 ≠ iter k 34313633 ∧
    iter k 30506770 ≠ iter k 274560929 ∧
    iter k 1953001234 ≠ iter k 17577011105 ∧
    iter k 3899420434 ≠ iter k 35094783905 ∧
    iter k 7801696018 ≠ iter k 70215264161 ∧
    iter k 62490177298 ≠ iter k 562411595681 ∧
    iter k 124775591698 ≠ iter k 1122980325281 ∧
    iter k 107995714580242 ≠ iter k 971961431222177 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ413
