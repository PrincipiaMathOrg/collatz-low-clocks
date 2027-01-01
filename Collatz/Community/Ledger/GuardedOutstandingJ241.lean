set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 241.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 241, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 241 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 241.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ241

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










/-- Cell 0 at j = 241: u = 0 + 241*2 = 482, B = 277714, arrivals 50/50. -/
theorem cell0_arrivals :
    iter 50 277714 = 1 ∧ iter 50 2499425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277714 ↔ P 2499425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 13196. -/
theorem cell0_meet : iter 25 277714 = iter 25 2499425 := by
  decide +kernel
/-- Cell 1 at j = 241: u = 1 + 241*4 = 965, B = 555922, arrivals 97/108. -/
theorem cell1_arrivals :
    iter 97 555922 = 1 ∧ iter 108 5003297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555922 ↔ P 5003297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 555922 ≠ iter k 5003297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 241: u = 7 + 241*8 = 1935, B = 1114642, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 1114642 = 1 ∧ iter 106 10031777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114642 ↔ P 10031777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 56558. -/
theorem cell2_meet : iter 36 1114642 = iter 36 10031777 := by
  decide +kernel
/-- Cell 3 at j = 241: u = 11 + 241*16 = 3867, B = 2227474, arrivals 64/126. -/
theorem cell3_arrivals :
    iter 64 2227474 = 1 ∧ iter 126 20047265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2227474 ↔ P 20047265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 2227474 = iter 125 20047265 := by
  decide +kernel
/-- Cell 4 at j = 241: u = 19 + 241*32 = 7731, B = 4453138, arrivals 222/127. -/
theorem cell4_arrivals :
    iter 222 4453138 = 1 ∧ iter 127 40078241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4453138 ↔ P 40078241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4453138 ≠ iter k 40078241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 241: u = 3 + 241*64 = 15427, B = 8886034, arrivals 85/96. -/
theorem cell5_arrivals :
    iter 85 8886034 = 1 ∧ iter 96 79974305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8886034 ↔ P 79974305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8886034 ≠ iter k 79974305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 241: u = 99 + 241*128 = 30947, B = 17825554, arrivals 64/186. -/
theorem cell6_arrivals :
    iter 64 17825554 = 1 ∧ iter 186 160429985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17825554 ↔ P 160429985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 17825554 = iter 185 160429985 := by
  decide +kernel
/-- Cell 7 at j = 241: u = 35 + 241*256 = 61731, B = 35557138, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 35557138 = 1 ∧ iter 98 320014241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35557138 ↔ P 320014241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 5339594. -/
theorem cell7_meet : iter 17 35557138 = iter 17 320014241 := by
  decide +kernel
/-- Cell 8 at j = 241: u = 419 + 241*512 = 123811, B = 71315218, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 71315218 = 1 ∧ iter 123 641836961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71315218 ↔ P 641836961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 6024017. -/
theorem cell8_meet : iter 21 71315218 = iter 21 641836961 := by
  decide +kernel
/-- Cell 9 at j = 241: u = 675 + 241*1024 = 247459, B = 142536466, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 142536466 = 1 ∧ iter 132 1282828193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142536466 ↔ P 1282828193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 6020048. -/
theorem cell9_meet : iter 22 142536466 = iter 22 1282828193 := by
  decide +kernel
/-- Cell 10 at j = 241: u = 163 + 241*2048 = 493731, B = 284389138, arrivals 87/255. -/
theorem cell10_arrivals :
    iter 87 284389138 = 1 ∧ iter 255 2559502241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284389138 ↔ P 2559502241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 284389138 = iter 254 2559502241 := by
  decide +kernel
/-- Cell 11 at j = 241: u = 1187 + 241*4096 = 988323, B = 569274130, arrivals 134/126. -/
theorem cell11_arrivals :
    iter 134 569274130 = 1 ∧ iter 126 5123467169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569274130 ↔ P 5123467169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 569274130 = iter 133 5123467169 := by
  decide +kernel
/-- Cell 12 at j = 241: u = 7331 + 241*8192 = 1981603, B = 1141403410, arrivals 116/219. -/
theorem cell12_arrivals :
    iter 116 1141403410 = 1 ∧ iter 219 10272630689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141403410 ↔ P 10272630689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1141403410 ≠ iter k 10272630689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 241: u = 3235 + 241*16384 = 3951779, B = 2276224786, arrivals 128/155. -/
theorem cell13_arrivals :
    iter 128 2276224786 = 1 ∧ iter 155 20486023073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2276224786 ↔ P 20486023073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2276224786 ≠ iter k 20486023073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 241: u = 11427 + 241*32768 = 7908515, B = 4555304722, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 4555304722 = 1 ∧ iter 205 40997742497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4555304722 ↔ P 40997742497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 5784860. -/
theorem cell14_meet : iter 54 4555304722 = iter 54 40997742497 := by
  decide +kernel
/-- Cell 16 at j = 241: u = 27811 + 241*131072 = 31616163, B = 18210909970, arrivals 107/161. -/
theorem cell16_arrivals :
    iter 107 18210909970 = 1 ∧ iter 161 163898189729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18210909970 ↔ P 163898189729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 18210909970 = iter 160 163898189729 := by
  decide +kernel
/-- Cell 17 at j = 241: u = 224419 + 241*262144 = 63401123, B = 36519046930, arrivals 94/94. -/
theorem cell17_arrivals :
    iter 94 36519046930 = 1 ∧ iter 94 328671422369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36519046930 ↔ P 328671422369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 45290. -/
theorem cell17_meet : iter 64 36519046930 = iter 64 328671422369 := by
  decide +kernel
/-- Cell 18 at j = 241: u = 93347 + 241*524288 = 126446755, B = 72833330962, arrivals 198/141. -/
theorem cell18_arrivals :
    iter 198 72833330962 = 1 ∧ iter 141 655499978657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72833330962 ↔ P 655499978657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 72833330962 ≠ iter k 655499978657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 241: u = 409824419 + 241*452984832 = 109579168931, B = 63117601304338, arrivals 184/211. -/
theorem cell28_arrivals :
    iter 184 63117601304338 = 1 ∧ iter 211 568058411739041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63117601304338 ↔ P 568058411739041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 63117601304338 ≠ iter k 568058411739041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 241: [1, 4, 5, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 555922 ≠ iter k 5003297 ∧
    iter k 4453138 ≠ iter k 40078241 ∧
    iter k 8886034 ≠ iter k 79974305 ∧
    iter k 1141403410 ≠ iter k 10272630689 ∧
    iter k 2276224786 ≠ iter k 20486023073 ∧
    iter k 72833330962 ≠ iter k 655499978657 ∧
    iter k 63117601304338 ≠ iter k 568058411739041 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ241
