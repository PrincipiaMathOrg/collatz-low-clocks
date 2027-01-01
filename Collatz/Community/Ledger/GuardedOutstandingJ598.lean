set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 598.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 598, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 598 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 598.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ598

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










/-- Cell 0 at j = 598: u = 0 + 598*2 = 1196, B = 688978, arrivals 186/148. -/
theorem cell0_arrivals :
    iter 186 688978 = 1 ∧ iter 148 6200801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688978 ↔ P 6200801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 185, value 2. -/
theorem cell0_meet : iter 185 688978 = iter 185 6200801 := by
  decide +kernel
/-- Cell 1 at j = 598: u = 1 + 598*4 = 2393, B = 1378450, arrivals 111/111. -/
theorem cell1_arrivals :
    iter 111 1378450 = 1 ∧ iter 111 12406049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1378450 ↔ P 12406049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 207002. -/
theorem cell1_meet : iter 17 1378450 = iter 17 12406049 := by
  decide +kernel
/-- Cell 2 at j = 598: u = 7 + 598*8 = 4791, B = 2759698, arrivals 104/77. -/
theorem cell2_arrivals :
    iter 104 2759698 = 1 ∧ iter 77 24837281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2759698 ↔ P 24837281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2759698 ≠ iter k 24837281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 598: u = 11 + 598*16 = 9579, B = 5517586, arrivals 94/216. -/
theorem cell3_arrivals :
    iter 94 5517586 = 1 ∧ iter 216 49658273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5517586 ↔ P 49658273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 215, value 2. -/
theorem cell3_meet : iter 215 5517586 = iter 215 49658273 := by
  decide +kernel
/-- Cell 4 at j = 598: u = 19 + 598*32 = 19155, B = 11033362, arrivals 114/114. -/
theorem cell4_arrivals :
    iter 114 11033362 = 1 ∧ iter 114 99300257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11033362 ↔ P 99300257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 38. -/
theorem cell4_meet : iter 99 11033362 = iter 99 99300257 := by
  decide +kernel
/-- Cell 5 at j = 598: u = 3 + 598*64 = 38275, B = 22046482, arrivals 115/172. -/
theorem cell5_arrivals :
    iter 115 22046482 = 1 ∧ iter 172 198418337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22046482 ↔ P 198418337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22046482 ≠ iter k 198418337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 598: u = 99 + 598*128 = 76643, B = 44146450, arrivals 97/219. -/
theorem cell6_arrivals :
    iter 97 44146450 = 1 ∧ iter 219 397318049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44146450 ↔ P 397318049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 44146450 = iter 218 397318049 := by
  decide +kernel
/-- Cell 7 at j = 598: u = 35 + 598*256 = 153123, B = 88198930, arrivals 82/117. -/
theorem cell7_arrivals :
    iter 82 88198930 = 1 ∧ iter 117 793790369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88198930 ↔ P 793790369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 88198930 ≠ iter k 793790369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 598: u = 419 + 598*512 = 306595, B = 176598802, arrivals 118/72. -/
theorem cell8_arrivals :
    iter 118 176598802 = 1 ∧ iter 72 1589389217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176598802 ↔ P 1589389217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 117, value 2. -/
theorem cell8_meet : iter 117 176598802 = iter 117 1589389217 := by
  decide +kernel
/-- Cell 9 at j = 598: u = 675 + 598*1024 = 613027, B = 353103634, arrivals 119/203. -/
theorem cell9_arrivals :
    iter 119 353103634 = 1 ∧ iter 203 3177932705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353103634 ↔ P 3177932705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 353103634 = iter 202 3177932705 := by
  decide +kernel
/-- Cell 10 at j = 598: u = 163 + 598*2048 = 1224867, B = 705523474, arrivals 147/139. -/
theorem cell10_arrivals :
    iter 147 705523474 = 1 ∧ iter 139 6349711265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705523474 ↔ P 6349711265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 705523474 = iter 146 6349711265 := by
  decide +kernel
/-- Cell 11 at j = 598: u = 1187 + 598*4096 = 2450595, B = 1411542802, arrivals 86/224. -/
theorem cell11_arrivals :
    iter 86 1411542802 = 1 ∧ iter 224 12703885217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1411542802 ↔ P 12703885217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 223, value 2. -/
theorem cell11_meet : iter 223 1411542802 = iter 223 12703885217 := by
  decide +kernel
/-- Cell 12 at j = 598: u = 7331 + 598*8192 = 4906147, B = 2825940754, arrivals 141/225. -/
theorem cell12_arrivals :
    iter 141 2825940754 = 1 ∧ iter 225 25433466785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2825940754 ↔ P 25433466785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 224, value 2. -/
theorem cell12_meet : iter 224 2825940754 = iter 224 25433466785 := by
  decide +kernel
/-- Cell 13 at j = 598: u = 3235 + 598*16384 = 9800867, B = 5645299474, arrivals 150/226. -/
theorem cell13_arrivals :
    iter 150 5645299474 = 1 ∧ iter 226 50807695265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5645299474 ↔ P 50807695265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 225, value 2. -/
theorem cell13_meet : iter 225 5645299474 = iter 225 50807695265 := by
  decide +kernel
/-- Cell 14 at j = 598: u = 11427 + 598*32768 = 19606691, B = 11293454098, arrivals 124/208. -/
theorem cell14_arrivals :
    iter 124 11293454098 = 1 ∧ iter 208 101641086881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11293454098 ↔ P 101641086881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 11293454098 = iter 207 101641086881 := by
  decide +kernel
/-- Cell 16 at j = 598: u = 27811 + 598*131072 = 78408867, B = 45163507474, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 45163507474 = 1 ∧ iter 126 406471567265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45163507474 ↔ P 406471567265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 2832293. -/
theorem cell16_meet : iter 52 45163507474 = iter 52 406471567265 := by
  decide +kernel
/-- Cell 17 at j = 598: u = 224419 + 598*262144 = 156986531, B = 90424241938, arrivals 146/206. -/
theorem cell17_arrivals :
    iter 146 90424241938 = 1 ∧ iter 206 813818177441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90424241938 ↔ P 813818177441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 90424241938 = iter 205 813818177441 := by
  decide +kernel
/-- Cell 18 at j = 598: u = 93347 + 598*524288 = 313617571, B = 180643720978, arrivals 128/128. -/
theorem cell18_arrivals :
    iter 128 180643720978 = 1 ∧ iter 128 1625793488801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180643720978 ↔ P 1625793488801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 38. -/
theorem cell18_meet : iter 113 180643720978 = iter 113 1625793488801 := by
  decide +kernel
/-- Cell 28 at j = 598: u = 409824419 + 598*452984832 = 271294753955, B = 156265778278162, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 156265778278162 = 1 ∧ iter 198 1406392004503457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156265778278162 ↔ P 1406392004503457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 883968815. -/
theorem cell28_meet : iter 84 156265778278162 = iter 84 1406392004503457 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 598: [2, 5, 7]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2759698 ≠ iter k 24837281 ∧
    iter k 22046482 ≠ iter k 198418337 ∧
    iter k 88198930 ≠ iter k 793790369 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k⟩

end GuardedOutstandingJ598
