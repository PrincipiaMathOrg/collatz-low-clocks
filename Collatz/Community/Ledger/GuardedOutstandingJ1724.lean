set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1724.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1724, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1724 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1724.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1724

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










/-- Cell 0 at j = 1724: u = 0 + 1724*2 = 3448, B = 1986130, arrivals 140/205. -/
theorem cell0_arrivals :
    iter 140 1986130 = 1 ∧ iter 205 17875169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1986130 ↔ P 17875169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1986130 ≠ iter k 17875169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1724: u = 1 + 1724*4 = 6897, B = 3972754, arrivals 84/87. -/
theorem cell1_arrivals :
    iter 84 3972754 = 1 ∧ iter 87 35754785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3972754 ↔ P 35754785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3972754 ≠ iter k 35754785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1724: u = 7 + 1724*8 = 13799, B = 7948306, arrivals 142/161. -/
theorem cell2_arrivals :
    iter 142 7948306 = 1 ∧ iter 161 71534753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7948306 ↔ P 71534753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7948306 ≠ iter k 71534753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1724: u = 11 + 1724*16 = 27595, B = 15894802, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 15894802 = 1 ∧ iter 113 143053217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15894802 ↔ P 143053217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 363332. -/
theorem cell3_meet : iter 53 15894802 = iter 53 143053217 := by
  decide +kernel
/-- Cell 4 at j = 1724: u = 19 + 1724*32 = 55187, B = 31787794, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 31787794 = 1 ∧ iter 144 286090145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31787794 ↔ P 286090145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 1006922. -/
theorem cell4_meet : iter 24 31787794 = iter 24 286090145 := by
  decide +kernel
/-- Cell 5 at j = 1724: u = 3 + 1724*64 = 110339, B = 63555346, arrivals 191/164. -/
theorem cell5_arrivals :
    iter 191 63555346 = 1 ∧ iter 164 571998113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63555346 ↔ P 571998113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 63555346 ≠ iter k 571998113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1724: u = 99 + 1724*128 = 220771, B = 127164178, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 127164178 = 1 ∧ iter 116 1144477601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127164178 ↔ P 1144477601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 5370797. -/
theorem cell6_meet : iter 22 127164178 = iter 22 1144477601 := by
  decide +kernel
/-- Cell 7 at j = 1724: u = 35 + 1724*256 = 441379, B = 254234386, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 254234386 = 1 ∧ iter 90 2288109473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254234386 ↔ P 2288109473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25452146. -/
theorem cell7_meet : iter 16 254234386 = iter 16 2288109473 := by
  decide +kernel
/-- Cell 8 at j = 1724: u = 419 + 1724*512 = 883107, B = 508669714, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 508669714 = 1 ∧ iter 148 4578027425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508669714 ↔ P 4578027425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 5735468. -/
theorem cell8_meet : iter 35 508669714 = iter 35 4578027425 := by
  decide +kernel
/-- Cell 9 at j = 1724: u = 675 + 1724*1024 = 1766051, B = 1017245458, arrivals 149/176. -/
theorem cell9_arrivals :
    iter 149 1017245458 = 1 ∧ iter 176 9155209121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017245458 ↔ P 9155209121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1017245458 ≠ iter k 9155209121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1724: u = 163 + 1724*2048 = 3530915, B = 2033807122, arrivals 93/142. -/
theorem cell10_arrivals :
    iter 93 2033807122 = 1 ∧ iter 142 18304264097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2033807122 ↔ P 18304264097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2033807122 ≠ iter k 18304264097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1724: u = 1187 + 1724*4096 = 7062691, B = 4068110098, arrivals 105/94. -/
theorem cell11_arrivals :
    iter 105 4068110098 = 1 ∧ iter 94 36612990881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4068110098 ↔ P 36612990881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4068110098 ≠ iter k 36612990881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1724: u = 7331 + 1724*8192 = 14130339, B = 8139075346, arrivals 152/339. -/
theorem cell12_arrivals :
    iter 152 8139075346 = 1 ∧ iter 339 73251678113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8139075346 ↔ P 73251678113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8139075346 ≠ iter k 73251678113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1724: u = 3235 + 1724*16384 = 28249251, B = 16271568658, arrivals 199/199. -/
theorem cell13_arrivals :
    iter 199 16271568658 = 1 ∧ iter 199 146444117921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16271568658 ↔ P 146444117921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 206402372. -/
theorem cell13_meet : iter 38 16271568658 = iter 38 146444117921 := by
  decide +kernel
/-- Cell 14 at j = 1724: u = 11427 + 1724*32768 = 56503459, B = 32545992466, arrivals 97/97. -/
theorem cell14_arrivals :
    iter 97 32545992466 = 1 ∧ iter 97 292913932193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32545992466 ↔ P 292913932193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 144975701. -/
theorem cell14_meet : iter 30 32545992466 = iter 30 292913932193 := by
  decide +kernel
/-- Cell 16 at j = 1724: u = 27811 + 1724*131072 = 225995939, B = 130173660946, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 130173660946 = 1 ∧ iter 113 1171562948513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130173660946 ↔ P 1171562948513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 289928441. -/
theorem cell16_meet : iter 31 130173660946 = iter 31 1171562948513 := by
  decide +kernel
/-- Cell 17 at j = 1724: u = 224419 + 1724*262144 = 452160675, B = 260444548882, arrivals 138/279. -/
theorem cell17_arrivals :
    iter 138 260444548882 = 1 ∧ iter 279 2344000939937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260444548882 ↔ P 2344000939937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 260444548882 ≠ iter k 2344000939937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1724: u = 93347 + 1724*524288 = 903965859, B = 520684334866, arrivals 204/185. -/
theorem cell18_arrivals :
    iter 204 520684334866 = 1 ∧ iter 185 4686159013793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520684334866 ↔ P 4686159013793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 520684334866 ≠ iter k 4686159013793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1724: u = 409824419 + 1724*452984832 = 781355674787, B = 450060868677394, arrivals 136/136. -/
theorem cell28_arrivals :
    iter 136 450060868677394 = 1 ∧ iter 136 4050547818096545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450060868677394 ↔ P 4050547818096545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 88, value 5893328. -/
theorem cell28_meet : iter 88 450060868677394 = iter 88 4050547818096545 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1724: [0, 1, 2, 5, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1986130 ≠ iter k 17875169 ∧
    iter k 3972754 ≠ iter k 35754785 ∧
    iter k 7948306 ≠ iter k 71534753 ∧
    iter k 63555346 ≠ iter k 571998113 ∧
    iter k 1017245458 ≠ iter k 9155209121 ∧
    iter k 2033807122 ≠ iter k 18304264097 ∧
    iter k 4068110098 ≠ iter k 36612990881 ∧
    iter k 8139075346 ≠ iter k 73251678113 ∧
    iter k 260444548882 ≠ iter k 2344000939937 ∧
    iter k 520684334866 ≠ iter k 4686159013793 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1724
