set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3099.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3099, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3099 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3099.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3099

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










/-- Cell 0 at j = 3099: u = 0 + 3099*2 = 6198, B = 3570130, arrivals 114/68. -/
theorem cell0_arrivals :
    iter 114 3570130 = 1 ∧ iter 68 32131169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3570130 ↔ P 32131169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3570130 = iter 113 32131169 := by
  decide +kernel
/-- Cell 1 at j = 3099: u = 1 + 3099*4 = 12397, B = 7140754, arrivals 99/172. -/
theorem cell1_arrivals :
    iter 99 7140754 = 1 ∧ iter 172 64266785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7140754 ↔ P 64266785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7140754 ≠ iter k 64266785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3099: u = 7 + 3099*8 = 24799, B = 14284306, arrivals 116/154. -/
theorem cell2_arrivals :
    iter 116 14284306 = 1 ∧ iter 154 128558753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14284306 ↔ P 128558753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14284306 = iter 153 128558753 := by
  decide +kernel
/-- Cell 3 at j = 3099: u = 11 + 3099*16 = 49595, B = 28566802, arrivals 117/174. -/
theorem cell3_arrivals :
    iter 117 28566802 = 1 ∧ iter 174 257101217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28566802 ↔ P 257101217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28566802 ≠ iter k 257101217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3099: u = 19 + 3099*32 = 99187, B = 57131794, arrivals 86/175. -/
theorem cell4_arrivals :
    iter 86 57131794 = 1 ∧ iter 175 514186145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57131794 ↔ P 514186145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57131794 ≠ iter k 514186145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3099: u = 3 + 3099*64 = 198339, B = 114243346, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 114243346 = 1 ∧ iter 157 1028190113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114243346 ↔ P 1028190113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 114243346 = iter 156 1028190113 := by
  decide +kernel
/-- Cell 6 at j = 3099: u = 99 + 3099*128 = 396771, B = 228540178, arrivals 204/177. -/
theorem cell6_arrivals :
    iter 204 228540178 = 1 ∧ iter 177 2056861601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228540178 ↔ P 2056861601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 228540178 ≠ iter k 2056861601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3099: u = 35 + 3099*256 = 793379, B = 456986386, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 456986386 = 1 ∧ iter 189 4112877473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456986386 ↔ P 4112877473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 781685741. -/
theorem cell7_meet : iter 23 456986386 = iter 23 4112877473 := by
  decide +kernel
/-- Cell 8 at j = 3099: u = 419 + 3099*512 = 1587107, B = 914173714, arrivals 141/206. -/
theorem cell8_arrivals :
    iter 141 914173714 = 1 ∧ iter 206 8227563425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914173714 ↔ P 8227563425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 914173714 ≠ iter k 8227563425 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3099: u = 675 + 3099*1024 = 3174051, B = 1828253458, arrivals 180/123. -/
theorem cell9_arrivals :
    iter 180 1828253458 = 1 ∧ iter 123 16454281121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1828253458 ↔ P 16454281121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1828253458 ≠ iter k 16454281121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3099: u = 163 + 3099*2048 = 6346915, B = 3655823122, arrivals 124/162. -/
theorem cell10_arrivals :
    iter 124 3655823122 = 1 ∧ iter 162 32902408097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3655823122 ↔ P 32902408097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3655823122 = iter 161 32902408097 := by
  decide +kernel
/-- Cell 11 at j = 3099: u = 1187 + 3099*4096 = 12694691, B = 7312142098, arrivals 182/163. -/
theorem cell11_arrivals :
    iter 182 7312142098 = 1 ∧ iter 163 65809278881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7312142098 ↔ P 65809278881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7312142098 ≠ iter k 65809278881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3099: u = 7331 + 3099*8192 = 25394339, B = 14627139346, arrivals 118/164. -/
theorem cell12_arrivals :
    iter 118 14627139346 = 1 ∧ iter 164 131644254113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14627139346 ↔ P 131644254113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14627139346 = iter 163 131644254113 := by
  decide +kernel
/-- Cell 13 at j = 3099: u = 3235 + 3099*16384 = 50777251, B = 29247696658, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 29247696658 = 1 ∧ iter 127 263229269921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29247696658 ↔ P 263229269921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 692. -/
theorem cell13_meet : iter 103 29247696658 = iter 103 263229269921 := by
  decide +kernel
/-- Cell 14 at j = 3099: u = 11427 + 3099*32768 = 101559459, B = 58498248466, arrivals 128/166. -/
theorem cell14_arrivals :
    iter 128 58498248466 = 1 ∧ iter 166 526484236193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58498248466 ↔ P 526484236193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 58498248466 = iter 165 526484236193 := by
  decide +kernel
/-- Cell 16 at j = 3099: u = 27811 + 3099*131072 = 406219939, B = 233982684946, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 233982684946 = 1 ∧ iter 130 2105844164513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233982684946 ↔ P 2105844164513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 463232369. -/
theorem cell16_meet : iter 28 233982684946 = iter 28 2105844164513 := by
  decide +kernel
/-- Cell 17 at j = 3099: u = 224419 + 3099*262144 = 812608675, B = 468062596882, arrivals 188/169. -/
theorem cell17_arrivals :
    iter 188 468062596882 = 1 ∧ iter 169 4212563371937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468062596882 ↔ P 4212563371937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 468062596882 ≠ iter k 4212563371937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3099: u = 93347 + 3099*524288 = 1624861859, B = 935920430866, arrivals 170/273. -/
theorem cell18_arrivals :
    iter 170 935920430866 = 1 ∧ iter 273 8423283877793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935920430866 ↔ P 8423283877793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 935920430866 ≠ iter k 8423283877793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3099: u = 409824419 + 3099*452984832 = 1404209818787, B = 808824855621394, arrivals 186/194. -/
theorem cell28_arrivals :
    iter 186 808824855621394 = 1 ∧ iter 194 7279423700592545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808824855621394 ↔ P 7279423700592545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 808824855621394 = iter 193 7279423700592545 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3099: [1, 3, 4, 6, 8, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7140754 ≠ iter k 64266785 ∧
    iter k 28566802 ≠ iter k 257101217 ∧
    iter k 57131794 ≠ iter k 514186145 ∧
    iter k 228540178 ≠ iter k 2056861601 ∧
    iter k 914173714 ≠ iter k 8227563425 ∧
    iter k 1828253458 ≠ iter k 16454281121 ∧
    iter k 7312142098 ≠ iter k 65809278881 ∧
    iter k 468062596882 ≠ iter k 4212563371937 ∧
    iter k 935920430866 ≠ iter k 8423283877793 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3099
