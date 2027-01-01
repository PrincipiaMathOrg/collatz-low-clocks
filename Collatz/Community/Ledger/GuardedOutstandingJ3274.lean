set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3274.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3274, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3274 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3274.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3274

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










/-- Cell 0 at j = 3274: u = 0 + 3274*2 = 6548, B = 3771730, arrivals 114/133. -/
theorem cell0_arrivals :
    iter 114 3771730 = 1 ∧ iter 133 33945569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3771730 ↔ P 33945569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3771730 ≠ iter k 33945569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3274: u = 1 + 3274*4 = 13097, B = 7543954, arrivals 58/153. -/
theorem cell1_arrivals :
    iter 58 7543954 = 1 ∧ iter 153 67895585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7543954 ↔ P 67895585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7543954 ≠ iter k 67895585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3274: u = 7 + 3274*8 = 26199, B = 15090706, arrivals 78/154. -/
theorem cell2_arrivals :
    iter 78 15090706 = 1 ∧ iter 154 135816353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15090706 ↔ P 135816353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 15090706 = iter 153 135816353 := by
  decide +kernel
/-- Cell 3 at j = 3274: u = 11 + 3274*16 = 52395, B = 30179602, arrivals 220/117. -/
theorem cell3_arrivals :
    iter 220 30179602 = 1 ∧ iter 117 271616417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30179602 ↔ P 271616417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30179602 ≠ iter k 271616417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3274: u = 19 + 3274*32 = 104787, B = 60357394, arrivals 80/156. -/
theorem cell4_arrivals :
    iter 80 60357394 = 1 ∧ iter 156 543216545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60357394 ↔ P 543216545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 60357394 = iter 155 543216545 := by
  decide +kernel
/-- Cell 5 at j = 3274: u = 3 + 3274*64 = 209539, B = 120694546, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 120694546 = 1 ∧ iter 157 1086250913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120694546 ↔ P 1086250913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 6451589. -/
theorem cell5_meet : iter 28 120694546 = iter 28 1086250913 := by
  decide +kernel
/-- Cell 6 at j = 3274: u = 99 + 3274*128 = 419171, B = 241442578, arrivals 204/158. -/
theorem cell6_arrivals :
    iter 204 241442578 = 1 ∧ iter 158 2172983201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241442578 ↔ P 2172983201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 241442578 = iter 203 2172983201 := by
  decide +kernel
/-- Cell 7 at j = 3274: u = 35 + 3274*256 = 838179, B = 482791186, arrivals 113/140. -/
theorem cell7_arrivals :
    iter 113 482791186 = 1 ∧ iter 140 4345120673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482791186 ↔ P 4345120673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 482791186 ≠ iter k 4345120673 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3274: u = 419 + 3274*512 = 1676707, B = 965783314, arrivals 187/149. -/
theorem cell8_arrivals :
    iter 187 965783314 = 1 ∧ iter 149 8692049825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965783314 ↔ P 8692049825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 965783314 = iter 186 8692049825 := by
  decide +kernel
/-- Cell 9 at j = 3274: u = 675 + 3274*1024 = 3353251, B = 1931472658, arrivals 123/161. -/
theorem cell9_arrivals :
    iter 123 1931472658 = 1 ∧ iter 161 17383253921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1931472658 ↔ P 17383253921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 1931472658 = iter 160 17383253921 := by
  decide +kernel
/-- Cell 10 at j = 3274: u = 163 + 3274*2048 = 6705315, B = 3862261522, arrivals 124/124. -/
theorem cell10_arrivals :
    iter 124 3862261522 = 1 ∧ iter 124 34760353697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3862261522 ↔ P 34760353697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 103, value 821. -/
theorem cell10_meet : iter 103 3862261522 = iter 103 34760353697 := by
  decide +kernel
/-- Cell 11 at j = 3274: u = 1187 + 3274*4096 = 13411491, B = 7725018898, arrivals 198/117. -/
theorem cell11_arrivals :
    iter 198 7725018898 = 1 ∧ iter 117 69525170081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7725018898 ↔ P 69525170081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7725018898 ≠ iter k 69525170081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3274: u = 7331 + 3274*8192 = 26827939, B = 15452892946, arrivals 88/275. -/
theorem cell12_arrivals :
    iter 88 15452892946 = 1 ∧ iter 275 139076036513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15452892946 ↔ P 139076036513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15452892946 ≠ iter k 139076036513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3274: u = 3235 + 3274*16384 = 53644451, B = 30899203858, arrivals 146/230. -/
theorem cell13_arrivals :
    iter 146 30899203858 = 1 ∧ iter 230 278092834721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30899203858 ↔ P 278092834721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 30899203858 = iter 229 278092834721 := by
  decide +kernel
/-- Cell 14 at j = 3274: u = 11427 + 3274*32768 = 107293859, B = 61801262866, arrivals 166/277. -/
theorem cell14_arrivals :
    iter 166 61801262866 = 1 ∧ iter 277 556211365793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61801262866 ↔ P 556211365793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61801262866 ≠ iter k 556211365793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3274: u = 27811 + 3274*131072 = 429157539, B = 247194742546, arrivals 195/130. -/
theorem cell16_arrivals :
    iter 195 247194742546 = 1 ∧ iter 130 2224752682913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247194742546 ↔ P 2224752682913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 247194742546 ≠ iter k 2224752682913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3274: u = 224419 + 3274*262144 = 858483875, B = 494486712082, arrivals 177/261. -/
theorem cell17_arrivals :
    iter 177 494486712082 = 1 ∧ iter 261 4450380408737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494486712082 ↔ P 4450380408737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 260, value 2. -/
theorem cell17_meet : iter 260 494486712082 = iter 260 4450380408737 := by
  decide +kernel
/-- Cell 18 at j = 3274: u = 93347 + 3274*524288 = 1716612259, B = 988768661266, arrivals 132/281. -/
theorem cell18_arrivals :
    iter 132 988768661266 = 1 ∧ iter 281 8898917951393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988768661266 ↔ P 8898917951393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 988768661266 ≠ iter k 8898917951393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3274: u = 409824419 + 3274*452984832 = 1483482164387, B = 854485726686994, arrivals 248/137. -/
theorem cell28_arrivals :
    iter 248 854485726686994 = 1 ∧ iter 137 7690371540182945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854485726686994 ↔ P 7690371540182945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 854485726686994 ≠ iter k 7690371540182945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3274: [0, 1, 3, 7, 11, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3771730 ≠ iter k 33945569 ∧
    iter k 7543954 ≠ iter k 67895585 ∧
    iter k 30179602 ≠ iter k 271616417 ∧
    iter k 482791186 ≠ iter k 4345120673 ∧
    iter k 7725018898 ≠ iter k 69525170081 ∧
    iter k 15452892946 ≠ iter k 139076036513 ∧
    iter k 61801262866 ≠ iter k 556211365793 ∧
    iter k 247194742546 ≠ iter k 2224752682913 ∧
    iter k 988768661266 ≠ iter k 8898917951393 ∧
    iter k 854485726686994 ≠ iter k 7690371540182945 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3274
