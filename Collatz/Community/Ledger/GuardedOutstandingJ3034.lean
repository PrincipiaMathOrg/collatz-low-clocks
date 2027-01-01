set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3034.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3034, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3034 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3034.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3034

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










/-- Cell 0 at j = 3034: u = 0 + 3034*2 = 6068, B = 3495250, arrivals 190/190. -/
theorem cell0_arrivals :
    iter 190 3495250 = 1 ∧ iter 190 31457249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3495250 ↔ P 31457249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 5752532. -/
theorem cell0_meet : iter 50 3495250 = iter 50 31457249 := by
  decide +kernel
/-- Cell 1 at j = 3034: u = 1 + 3034*4 = 12137, B = 6990994, arrivals 172/164. -/
theorem cell1_arrivals :
    iter 172 6990994 = 1 ∧ iter 164 62918945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6990994 ↔ P 62918945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 6990994 = iter 171 62918945 := by
  decide +kernel
/-- Cell 2 at j = 3034: u = 7 + 3034*8 = 24279, B = 13984786, arrivals 119/89. -/
theorem cell2_arrivals :
    iter 119 13984786 = 1 ∧ iter 89 125863073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13984786 ↔ P 125863073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 13984786 = iter 118 125863073 := by
  decide +kernel
/-- Cell 3 at j = 3034: u = 11 + 3034*16 = 48555, B = 27967762, arrivals 188/166. -/
theorem cell3_arrivals :
    iter 188 27967762 = 1 ∧ iter 166 251709857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27967762 ↔ P 251709857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 27967762 = iter 187 251709857 := by
  decide +kernel
/-- Cell 4 at j = 3034: u = 19 + 3034*32 = 97107, B = 55933714, arrivals 91/167. -/
theorem cell4_arrivals :
    iter 91 55933714 = 1 ∧ iter 167 503403425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55933714 ↔ P 503403425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 55933714 = iter 166 503403425 := by
  decide +kernel
/-- Cell 5 at j = 3034: u = 3 + 3034*64 = 194179, B = 111847186, arrivals 122/141. -/
theorem cell5_arrivals :
    iter 122 111847186 = 1 ∧ iter 141 1006624673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111847186 ↔ P 1006624673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111847186 ≠ iter k 1006624673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3034: u = 99 + 3034*128 = 388451, B = 223747858, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 223747858 = 1 ∧ iter 169 2013730721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223747858 ↔ P 2013730721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 182. -/
theorem cell6_meet : iter 109 223747858 = iter 109 2013730721 := by
  decide +kernel
/-- Cell 7 at j = 3034: u = 35 + 3034*256 = 776739, B = 447401746, arrivals 170/94. -/
theorem cell7_arrivals :
    iter 170 447401746 = 1 ∧ iter 94 4026615713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447401746 ↔ P 4026615713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 447401746 = iter 169 4026615713 := by
  decide +kernel
/-- Cell 8 at j = 3034: u = 419 + 3034*512 = 1553827, B = 895004434, arrivals 217/236. -/
theorem cell8_arrivals :
    iter 217 895004434 = 1 ∧ iter 236 8055039905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895004434 ↔ P 8055039905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 895004434 ≠ iter k 8055039905 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3034: u = 675 + 3034*1024 = 3107491, B = 1789914898, arrivals 115/172. -/
theorem cell9_arrivals :
    iter 115 1789914898 = 1 ∧ iter 172 16109234081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1789914898 ↔ P 16109234081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1789914898 ≠ iter k 16109234081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3034: u = 163 + 3034*2048 = 6213795, B = 3579146002, arrivals 127/200. -/
theorem cell10_arrivals :
    iter 127 3579146002 = 1 ∧ iter 200 32212314017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3579146002 ↔ P 32212314017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3579146002 ≠ iter k 32212314017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3034: u = 1187 + 3034*4096 = 12428451, B = 7158787858, arrivals 144/136. -/
theorem cell11_arrivals :
    iter 144 7158787858 = 1 ∧ iter 136 64429090721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7158787858 ↔ P 64429090721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7158787858 = iter 143 64429090721 := by
  decide +kernel
/-- Cell 12 at j = 3034: u = 7331 + 3034*8192 = 24861859, B = 14320430866, arrivals 221/221. -/
theorem cell12_arrivals :
    iter 221 14320430866 = 1 ∧ iter 221 128883877793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14320430866 ↔ P 128883877793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 102527. -/
theorem cell12_meet : iter 90 14320430866 = iter 90 128883877793 := by
  decide +kernel
/-- Cell 13 at j = 3034: u = 3235 + 3034*16384 = 49712291, B = 28634279698, arrivals 241/230. -/
theorem cell13_arrivals :
    iter 241 28634279698 = 1 ∧ iter 230 257708517281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28634279698 ↔ P 257708517281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28634279698 ≠ iter k 257708517281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3034: u = 11427 + 3034*32768 = 99429539, B = 57271414546, arrivals 131/242. -/
theorem cell14_arrivals :
    iter 131 57271414546 = 1 ∧ iter 242 515442730913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57271414546 ↔ P 515442730913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57271414546 ≠ iter k 515442730913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3034: u = 27811 + 3034*131072 = 397700259, B = 229075349266, arrivals 149/179. -/
theorem cell16_arrivals :
    iter 149 229075349266 = 1 ∧ iter 179 2061678143393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229075349266 ↔ P 2061678143393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 229075349266 = iter 178 2061678143393 := by
  decide +kernel
/-- Cell 17 at j = 3034: u = 224419 + 3034*262144 = 795569315, B = 458247925522, arrivals 104/245. -/
theorem cell17_arrivals :
    iter 104 458247925522 = 1 ∧ iter 245 4124231329697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458247925522 ↔ P 4124231329697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 458247925522 ≠ iter k 4124231329697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3034: u = 93347 + 3034*524288 = 1590783139, B = 916291088146, arrivals 208/227. -/
theorem cell18_arrivals :
    iter 208 916291088146 = 1 ∧ iter 227 8246619793313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916291088146 ↔ P 8246619793313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 916291088146 ≠ iter k 8246619793313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3034: u = 409824419 + 3034*452984832 = 1374765804707, B = 791865103511314, arrivals 232/270. -/
theorem cell28_arrivals :
    iter 232 791865103511314 = 1 ∧ iter 270 7126785931601825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791865103511314 ↔ P 7126785931601825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 791865103511314 = iter 269 7126785931601825 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3034: [5, 8, 9, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 111847186 ≠ iter k 1006624673 ∧
    iter k 895004434 ≠ iter k 8055039905 ∧
    iter k 1789914898 ≠ iter k 16109234081 ∧
    iter k 3579146002 ≠ iter k 32212314017 ∧
    iter k 28634279698 ≠ iter k 257708517281 ∧
    iter k 57271414546 ≠ iter k 515442730913 ∧
    iter k 458247925522 ≠ iter k 4124231329697 ∧
    iter k 916291088146 ≠ iter k 8246619793313 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3034
