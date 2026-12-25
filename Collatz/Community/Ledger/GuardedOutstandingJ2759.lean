set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2759.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2759, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2759 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2759.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2759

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










/-- Cell 0 at j = 2759: u = 0 + 2759*2 = 5518, B = 3178450, arrivals 98/174. -/
theorem cell0_arrivals :
    iter 98 3178450 = 1 ∧ iter 174 28606049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3178450 ↔ P 28606049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3178450 = iter 173 28606049 := by
  decide +kernel
/-- Cell 1 at j = 2759: u = 1 + 2759*4 = 11037, B = 6357394, arrivals 83/194. -/
theorem cell1_arrivals :
    iter 83 6357394 = 1 ∧ iter 194 57216545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6357394 ↔ P 57216545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6357394 ≠ iter k 57216545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2759: u = 7 + 2759*8 = 22079, B = 12717586, arrivals 119/111. -/
theorem cell2_arrivals :
    iter 119 12717586 = 1 ∧ iter 111 114458273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12717586 ↔ P 114458273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 12717586 = iter 118 114458273 := by
  decide +kernel
/-- Cell 3 at j = 2759: u = 11 + 2759*16 = 44155, B = 25433362, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 25433362 = 1 ∧ iter 74 228900257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25433362 ↔ P 228900257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 1064. -/
theorem cell3_meet : iter 51 25433362 = iter 51 228900257 := by
  decide +kernel
/-- Cell 4 at j = 2759: u = 19 + 2759*32 = 88307, B = 50864914, arrivals 178/75. -/
theorem cell4_arrivals :
    iter 178 50864914 = 1 ∧ iter 75 457784225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50864914 ↔ P 457784225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50864914 ≠ iter k 457784225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2759: u = 3 + 2759*64 = 176579, B = 101709586, arrivals 179/179. -/
theorem cell5_arrivals :
    iter 179 101709586 = 1 ∧ iter 179 915386273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101709586 ↔ P 915386273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 19330733. -/
theorem cell5_meet : iter 23 101709586 = iter 23 915386273 := by
  decide +kernel
/-- Cell 6 at j = 2759: u = 99 + 2759*128 = 353251, B = 203472658, arrivals 104/77. -/
theorem cell6_arrivals :
    iter 104 203472658 = 1 ∧ iter 77 1831253921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203472658 ↔ P 1831253921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 203472658 ≠ iter k 1831253921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2759: u = 35 + 2759*256 = 706339, B = 406851346, arrivals 116/162. -/
theorem cell7_arrivals :
    iter 116 406851346 = 1 ∧ iter 162 3661662113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406851346 ↔ P 3661662113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 406851346 = iter 161 3661662113 := by
  decide +kernel
/-- Cell 8 at j = 2759: u = 419 + 2759*512 = 1413027, B = 813903634, arrivals 106/128. -/
theorem cell8_arrivals :
    iter 106 813903634 = 1 ∧ iter 128 7325132705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813903634 ↔ P 7325132705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 813903634 = iter 127 7325132705 := by
  decide +kernel
/-- Cell 9 at j = 2759: u = 675 + 2759*1024 = 2825891, B = 1627713298, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1627713298 = 1 ∧ iter 107 14649419681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1627713298 ↔ P 14649419681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 382358. -/
theorem cell9_meet : iter 39 1627713298 = iter 39 14649419681 := by
  decide +kernel
/-- Cell 10 at j = 2759: u = 163 + 2759*2048 = 5650595, B = 3254742802, arrivals 203/165. -/
theorem cell10_arrivals :
    iter 203 3254742802 = 1 ∧ iter 165 29292685217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3254742802 ↔ P 29292685217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3254742802 = iter 202 29292685217 := by
  decide +kernel
/-- Cell 11 at j = 2759: u = 1187 + 2759*4096 = 11302051, B = 6509981458, arrivals 204/307. -/
theorem cell11_arrivals :
    iter 204 6509981458 = 1 ∧ iter 307 58589833121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6509981458 ↔ P 58589833121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6509981458 ≠ iter k 58589833121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2759: u = 7331 + 2759*8192 = 22609059, B = 13022818066, arrivals 132/167. -/
theorem cell12_arrivals :
    iter 132 13022818066 = 1 ∧ iter 167 117205362593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13022818066 ↔ P 117205362593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13022818066 ≠ iter k 117205362593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2759: u = 3235 + 2759*16384 = 45206691, B = 26039054098, arrivals 68/309. -/
theorem cell13_arrivals :
    iter 68 26039054098 = 1 ∧ iter 309 234351486881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26039054098 ↔ P 234351486881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26039054098 ≠ iter k 234351486881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2759: u = 11427 + 2759*32768 = 90418339, B = 52080963346, arrivals 196/196. -/
theorem cell14_arrivals :
    iter 196 52080963346 = 1 ∧ iter 196 468728670113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52080963346 ↔ P 468728670113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 344. -/
theorem cell14_meet : iter 173 52080963346 = iter 173 468728670113 := by
  decide +kernel
/-- Cell 16 at j = 2759: u = 27811 + 2759*131072 = 361655459, B = 208313544466, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 208313544466 = 1 ∧ iter 209 1874821900193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208313544466 ↔ P 1874821900193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 695947484. -/
theorem cell16_meet : iter 32 208313544466 = iter 32 1874821900193 := by
  decide +kernel
/-- Cell 17 at j = 2759: u = 224419 + 2759*262144 = 723479715, B = 416724315922, arrivals 88/237. -/
theorem cell17_arrivals :
    iter 88 416724315922 = 1 ∧ iter 237 3750518843297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416724315922 ↔ P 3750518843297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 416724315922 ≠ iter k 3750518843297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2759: u = 93347 + 2759*524288 = 1446603939, B = 833243868946, arrivals 192/138. -/
theorem cell18_arrivals :
    iter 192 833243868946 = 1 ∧ iter 138 7499194820513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833243868946 ↔ P 7499194820513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 833243868946 = iter 191 7499194820513 := by
  decide +kernel
/-- Cell 28 at j = 2759: u = 409824419 + 2759*452984832 = 1250194975907, B = 720112306122514, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 720112306122514 = 1 ∧ iter 208 6481010755102625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720112306122514 ↔ P 6481010755102625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 34331831633. -/
theorem cell28_meet : iter 73 720112306122514 = iter 73 6481010755102625 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2759: [1, 4, 6, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6357394 ≠ iter k 57216545 ∧
    iter k 50864914 ≠ iter k 457784225 ∧
    iter k 203472658 ≠ iter k 1831253921 ∧
    iter k 6509981458 ≠ iter k 58589833121 ∧
    iter k 13022818066 ≠ iter k 117205362593 ∧
    iter k 26039054098 ≠ iter k 234351486881 ∧
    iter k 416724315922 ≠ iter k 3750518843297 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2759
