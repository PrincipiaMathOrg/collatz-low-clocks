set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 727.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 727, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 727 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 727.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ727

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










/-- Cell 0 at j = 727: u = 0 + 727*2 = 1454, B = 837586, arrivals 77/115. -/
theorem cell0_arrivals :
    iter 77 837586 = 1 ∧ iter 115 7538273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837586 ↔ P 7538273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 837586 = iter 114 7538273 := by
  decide +kernel
/-- Cell 1 at j = 727: u = 1 + 727*4 = 2909, B = 1675666, arrivals 97/78. -/
theorem cell1_arrivals :
    iter 97 1675666 = 1 ∧ iter 78 15080993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1675666 ↔ P 15080993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1675666 ≠ iter k 15080993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 727: u = 7 + 727*8 = 5823, B = 3354130, arrivals 155/155. -/
theorem cell2_arrivals :
    iter 155 3354130 = 1 ∧ iter 155 30187169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3354130 ↔ P 30187169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 21566. -/
theorem cell2_meet : iter 58 3354130 = iter 58 30187169 := by
  decide +kernel
/-- Cell 3 at j = 727: u = 11 + 727*16 = 11643, B = 6706450, arrivals 137/83. -/
theorem cell3_arrivals :
    iter 137 6706450 = 1 ∧ iter 83 60358049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6706450 ↔ P 60358049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 6706450 = iter 136 60358049 := by
  decide +kernel
/-- Cell 4 at j = 727: u = 19 + 727*32 = 23283, B = 13411090, arrivals 62/111. -/
theorem cell4_arrivals :
    iter 62 13411090 = 1 ∧ iter 111 120699809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13411090 ↔ P 120699809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13411090 ≠ iter k 120699809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 727: u = 3 + 727*64 = 46531, B = 26801938, arrivals 223/185. -/
theorem cell5_arrivals :
    iter 223 26801938 = 1 ∧ iter 185 241217441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26801938 ↔ P 241217441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 222, value 2. -/
theorem cell5_meet : iter 222 26801938 = iter 222 241217441 := by
  decide +kernel
/-- Cell 6 at j = 727: u = 99 + 727*128 = 93155, B = 53657362, arrivals 148/121. -/
theorem cell6_arrivals :
    iter 148 53657362 = 1 ∧ iter 121 482916257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53657362 ↔ P 482916257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 53657362 ≠ iter k 482916257 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 727: u = 35 + 727*256 = 186147, B = 107220754, arrivals 187/84. -/
theorem cell7_arrivals :
    iter 187 107220754 = 1 ∧ iter 84 964986785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107220754 ↔ P 964986785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 107220754 ≠ iter k 964986785 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 727: u = 419 + 727*512 = 372643, B = 214642450, arrivals 150/169. -/
theorem cell8_arrivals :
    iter 150 214642450 = 1 ∧ iter 169 1931782049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214642450 ↔ P 1931782049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 214642450 ≠ iter k 1931782049 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 727: u = 675 + 727*1024 = 745123, B = 429190930, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 429190930 = 1 ∧ iter 116 3862718369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429190930 ↔ P 3862718369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 3823652. -/
theorem cell9_meet : iter 29 429190930 = iter 29 3862718369 := by
  decide +kernel
/-- Cell 10 at j = 727: u = 163 + 727*2048 = 1489059, B = 857698066, arrivals 125/190. -/
theorem cell10_arrivals :
    iter 125 857698066 = 1 ∧ iter 190 7719282593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857698066 ↔ P 7719282593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 857698066 ≠ iter k 7719282593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 727: u = 1187 + 727*4096 = 2978979, B = 1715891986, arrivals 88/199. -/
theorem cell11_arrivals :
    iter 88 1715891986 = 1 ∧ iter 199 15443027873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1715891986 ↔ P 15443027873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1715891986 ≠ iter k 15443027873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 727: u = 7331 + 727*8192 = 5962915, B = 3434639122, arrivals 173/230. -/
theorem cell12_arrivals :
    iter 173 3434639122 = 1 ∧ iter 230 30911752097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3434639122 ↔ P 30911752097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3434639122 ≠ iter k 30911752097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 727: u = 3235 + 727*16384 = 11914403, B = 6862696210, arrivals 258/277. -/
theorem cell13_arrivals :
    iter 258 6862696210 = 1 ∧ iter 277 61764265889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6862696210 ↔ P 61764265889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6862696210 ≠ iter k 61764265889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 727: u = 11427 + 727*32768 = 23833763, B = 13728247570, arrivals 137/186. -/
theorem cell14_arrivals :
    iter 137 13728247570 = 1 ∧ iter 186 123554228129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13728247570 ↔ P 123554228129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13728247570 ≠ iter k 123554228129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 727: u = 27811 + 727*131072 = 95317155, B = 54902681362, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 54902681362 = 1 ∧ iter 123 494124132257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54902681362 ↔ P 494124132257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 517043. -/
theorem cell16_meet : iter 69 54902681362 = iter 69 494124132257 := by
  decide +kernel
/-- Cell 17 at j = 727: u = 224419 + 727*262144 = 190803107, B = 109902589714, arrivals 235/170. -/
theorem cell17_arrivals :
    iter 235 109902589714 = 1 ∧ iter 170 989123307425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109902589714 ↔ P 989123307425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 109902589714 ≠ iter k 989123307425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 727: u = 93347 + 727*524288 = 381250723, B = 219600416530, arrivals 206/125. -/
theorem cell18_arrivals :
    iter 206 219600416530 = 1 ∧ iter 125 1976403748769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219600416530 ↔ P 1976403748769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 219600416530 ≠ iter k 1976403748769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 727: u = 409824419 + 727*452984832 = 329729797283, B = 189924363235090, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 189924363235090 = 1 ∧ iter 241 1709319269115809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189924363235090 ↔ P 1709319269115809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 44614104311. -/
theorem cell28_meet : iter 39 189924363235090 = iter 39 1709319269115809 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 727: [1, 4, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1675666 ≠ iter k 15080993 ∧
    iter k 13411090 ≠ iter k 120699809 ∧
    iter k 53657362 ≠ iter k 482916257 ∧
    iter k 107220754 ≠ iter k 964986785 ∧
    iter k 214642450 ≠ iter k 1931782049 ∧
    iter k 857698066 ≠ iter k 7719282593 ∧
    iter k 1715891986 ≠ iter k 15443027873 ∧
    iter k 3434639122 ≠ iter k 30911752097 ∧
    iter k 6862696210 ≠ iter k 61764265889 ∧
    iter k 13728247570 ≠ iter k 123554228129 ∧
    iter k 109902589714 ≠ iter k 989123307425 ∧
    iter k 219600416530 ≠ iter k 1976403748769 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ727
