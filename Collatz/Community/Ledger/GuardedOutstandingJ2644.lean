set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2644.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2644, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2644 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2644.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2644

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










/-- Cell 0 at j = 2644: u = 0 + 2644*2 = 5288, B = 3045970, arrivals 90/128. -/
theorem cell0_arrivals :
    iter 90 3045970 = 1 ∧ iter 128 27413729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3045970 ↔ P 27413729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3045970 = iter 127 27413729 := by
  decide +kernel
/-- Cell 1 at j = 2644: u = 1 + 2644*4 = 10577, B = 6092434, arrivals 121/110. -/
theorem cell1_arrivals :
    iter 121 6092434 = 1 ∧ iter 110 54831905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6092434 ↔ P 54831905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6092434 ≠ iter k 54831905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2644: u = 7 + 2644*8 = 21159, B = 12187666, arrivals 157/157. -/
theorem cell2_arrivals :
    iter 157 12187666 = 1 ∧ iter 157 109688993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12187666 ↔ P 109688993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 880490. -/
theorem cell2_meet : iter 45 12187666 = iter 45 109688993 := by
  decide +kernel
/-- Cell 3 at j = 2644: u = 11 + 2644*16 = 42315, B = 24373522, arrivals 158/177. -/
theorem cell3_arrivals :
    iter 158 24373522 = 1 ∧ iter 177 219361697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24373522 ↔ P 219361697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24373522 ≠ iter k 219361697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2644: u = 19 + 2644*32 = 84627, B = 48745234, arrivals 78/151. -/
theorem cell4_arrivals :
    iter 78 48745234 = 1 ∧ iter 151 438707105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48745234 ↔ P 438707105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48745234 ≠ iter k 438707105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2644: u = 3 + 2644*64 = 169219, B = 97470226, arrivals 236/117. -/
theorem cell5_arrivals :
    iter 236 97470226 = 1 ∧ iter 117 877232033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97470226 ↔ P 877232033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97470226 ≠ iter k 877232033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2644: u = 99 + 2644*128 = 338531, B = 194993938, arrivals 126/161. -/
theorem cell6_arrivals :
    iter 126 194993938 = 1 ∧ iter 161 1754945441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194993938 ↔ P 1754945441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194993938 ≠ iter k 1754945441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2644: u = 35 + 2644*256 = 676899, B = 389893906, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 389893906 = 1 ∧ iter 81 3509045153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389893906 ↔ P 3509045153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39033416. -/
theorem cell7_meet : iter 16 389893906 = iter 16 3509045153 := by
  decide +kernel
/-- Cell 8 at j = 2644: u = 419 + 2644*512 = 1354147, B = 779988754, arrivals 174/128. -/
theorem cell8_arrivals :
    iter 174 779988754 = 1 ∧ iter 128 7019898785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779988754 ↔ P 7019898785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 779988754 = iter 173 7019898785 := by
  decide +kernel
/-- Cell 9 at j = 2644: u = 675 + 2644*1024 = 2708131, B = 1559883538, arrivals 175/156. -/
theorem cell9_arrivals :
    iter 175 1559883538 = 1 ∧ iter 156 14038951841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1559883538 ↔ P 14038951841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1559883538 ≠ iter k 14038951841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2644: u = 163 + 2644*2048 = 5415075, B = 3119083282, arrivals 157/241. -/
theorem cell10_arrivals :
    iter 157 3119083282 = 1 ∧ iter 241 28071749537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3119083282 ↔ P 28071749537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 3119083282 = iter 240 28071749537 := by
  decide +kernel
/-- Cell 11 at j = 2644: u = 1187 + 2644*4096 = 10831011, B = 6238662418, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 6238662418 = 1 ∧ iter 177 56147961761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6238662418 ↔ P 56147961761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 13895021. -/
theorem cell11_meet : iter 31 6238662418 = iter 31 56147961761 := by
  decide +kernel
/-- Cell 12 at j = 2644: u = 7331 + 2644*8192 = 21666979, B = 12480179986, arrivals 132/186. -/
theorem cell12_arrivals :
    iter 132 12480179986 = 1 ∧ iter 186 112321619873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12480179986 ↔ P 112321619873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12480179986 = iter 185 112321619873 := by
  decide +kernel
/-- Cell 13 at j = 2644: u = 3235 + 2644*16384 = 43322531, B = 24953777938, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 24953777938 = 1 ∧ iter 141 224584001441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24953777938 ↔ P 224584001441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 47054. -/
theorem cell13_meet : iter 84 24953777938 = iter 84 224584001441 := by
  decide +kernel
/-- Cell 14 at j = 2644: u = 11427 + 2644*32768 = 86650019, B = 49910411026, arrivals 123/207. -/
theorem cell14_arrivals :
    iter 123 49910411026 = 1 ∧ iter 207 449193699233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49910411026 ↔ P 449193699233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 49910411026 = iter 206 449193699233 := by
  decide +kernel
/-- Cell 16 at j = 2644: u = 27811 + 2644*131072 = 346582179, B = 199631335186, arrivals 144/125. -/
theorem cell16_arrivals :
    iter 144 199631335186 = 1 ∧ iter 125 1796682016673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199631335186 ↔ P 1796682016673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 199631335186 ≠ iter k 1796682016673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2644: u = 224419 + 2644*262144 = 693333155, B = 399359897362, arrivals 137/332. -/
theorem cell17_arrivals :
    iter 137 399359897362 = 1 ∧ iter 332 3594239076257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399359897362 ↔ P 3594239076257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 399359897362 ≠ iter k 3594239076257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2644: u = 93347 + 2644*524288 = 1386310819, B = 798515031826, arrivals 127/165. -/
theorem cell18_arrivals :
    iter 127 798515031826 = 1 ∧ iter 165 7186635286433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798515031826 ↔ P 7186635286433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 798515031826 = iter 164 7186635286433 := by
  decide +kernel
/-- Cell 28 at j = 2644: u = 409824419 + 2644*452984832 = 1198101720227, B = 690106590850834, arrivals 319/170. -/
theorem cell28_arrivals :
    iter 319 690106590850834 = 1 ∧ iter 170 6210959317657505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690106590850834 ↔ P 6210959317657505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 690106590850834 ≠ iter k 6210959317657505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2644: [1, 3, 4, 5, 6, 9, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6092434 ≠ iter k 54831905 ∧
    iter k 24373522 ≠ iter k 219361697 ∧
    iter k 48745234 ≠ iter k 438707105 ∧
    iter k 97470226 ≠ iter k 877232033 ∧
    iter k 194993938 ≠ iter k 1754945441 ∧
    iter k 1559883538 ≠ iter k 14038951841 ∧
    iter k 199631335186 ≠ iter k 1796682016673 ∧
    iter k 399359897362 ≠ iter k 3594239076257 ∧
    iter k 690106590850834 ≠ iter k 6210959317657505 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2644
