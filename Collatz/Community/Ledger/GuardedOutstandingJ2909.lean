set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2909.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2909, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2909 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2909.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2909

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










/-- Cell 0 at j = 2909: u = 0 + 2909*2 = 5818, B = 3351250, arrivals 136/136. -/
theorem cell0_arrivals :
    iter 136 3351250 = 1 ∧ iter 136 30161249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3351250 ↔ P 30161249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 9578. -/
theorem cell0_meet : iter 56 3351250 = iter 56 30161249 := by
  decide +kernel
/-- Cell 1 at j = 2909: u = 1 + 2909*4 = 11637, B = 6702994, arrivals 156/80. -/
theorem cell1_arrivals :
    iter 156 6702994 = 1 ∧ iter 80 60326945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6702994 ↔ P 60326945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6702994 = iter 155 60326945 := by
  decide +kernel
/-- Cell 2 at j = 2909: u = 7 + 2909*8 = 23279, B = 13408786, arrivals 84/119. -/
theorem cell2_arrivals :
    iter 84 13408786 = 1 ∧ iter 119 120679073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13408786 ↔ P 120679073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13408786 ≠ iter k 120679073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2909: u = 11 + 2909*16 = 46555, B = 26815762, arrivals 158/85. -/
theorem cell3_arrivals :
    iter 158 26815762 = 1 ∧ iter 85 241341857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26815762 ↔ P 241341857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26815762 ≠ iter k 241341857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2909: u = 19 + 2909*32 = 93107, B = 53629714, arrivals 83/159. -/
theorem cell4_arrivals :
    iter 83 53629714 = 1 ∧ iter 159 482667425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53629714 ↔ P 482667425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 53629714 = iter 158 482667425 := by
  decide +kernel
/-- Cell 5 at j = 2909: u = 3 + 2909*64 = 186179, B = 107239186, arrivals 168/195. -/
theorem cell5_arrivals :
    iter 168 107239186 = 1 ∧ iter 195 965152673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107239186 ↔ P 965152673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107239186 ≠ iter k 965152673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2909: u = 99 + 2909*128 = 372451, B = 214531858, arrivals 123/169. -/
theorem cell6_arrivals :
    iter 123 214531858 = 1 ∧ iter 169 1930786721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214531858 ↔ P 1930786721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 214531858 = iter 168 1930786721 := by
  decide +kernel
/-- Cell 7 at j = 2909: u = 35 + 2909*256 = 744739, B = 428969746, arrivals 86/116. -/
theorem cell7_arrivals :
    iter 86 428969746 = 1 ∧ iter 116 3860727713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428969746 ↔ P 3860727713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 2. -/
theorem cell7_meet : iter 115 428969746 = iter 115 3860727713 := by
  decide +kernel
/-- Cell 8 at j = 2909: u = 419 + 2909*512 = 1489827, B = 858140434, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 858140434 = 1 ∧ iter 163 7723263905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858140434 ↔ P 7723263905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 408665. -/
theorem cell8_meet : iter 57 858140434 = iter 57 7723263905 := by
  decide +kernel
/-- Cell 9 at j = 2909: u = 675 + 2909*1024 = 2979491, B = 1716186898, arrivals 164/202. -/
theorem cell9_arrivals :
    iter 164 1716186898 = 1 ∧ iter 202 15445682081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1716186898 ↔ P 15445682081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 201, value 2. -/
theorem cell9_meet : iter 201 1716186898 = iter 201 15445682081 := by
  decide +kernel
/-- Cell 10 at j = 2909: u = 163 + 2909*2048 = 5957795, B = 3431690002, arrivals 89/138. -/
theorem cell10_arrivals :
    iter 89 3431690002 = 1 ∧ iter 138 30885210017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3431690002 ↔ P 30885210017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3431690002 ≠ iter k 30885210017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2909: u = 1187 + 2909*4096 = 11916451, B = 6863875858, arrivals 174/201. -/
theorem cell11_arrivals :
    iter 174 6863875858 = 1 ∧ iter 201 61774882721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6863875858 ↔ P 61774882721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6863875858 ≠ iter k 61774882721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2909: u = 7331 + 2909*8192 = 23837859, B = 13730606866, arrivals 129/105. -/
theorem cell12_arrivals :
    iter 129 13730606866 = 1 ∧ iter 105 123575461793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13730606866 ↔ P 123575461793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 13730606866 = iter 128 123575461793 := by
  decide +kernel
/-- Cell 13 at j = 2909: u = 3235 + 2909*16384 = 47664291, B = 27454631698, arrivals 92/92. -/
theorem cell13_arrivals :
    iter 92 27454631698 = 1 ∧ iter 92 247091685281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27454631698 ↔ P 247091685281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 103187504. -/
theorem cell13_meet : iter 35 27454631698 = iter 35 247091685281 := by
  decide +kernel
/-- Cell 14 at j = 2909: u = 11427 + 2909*32768 = 95333539, B = 54912118546, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 54912118546 = 1 ∧ iter 177 494209066913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54912118546 ↔ P 494209066913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 495885068. -/
theorem cell14_meet : iter 48 54912118546 = iter 48 494209066913 := by
  decide +kernel
/-- Cell 16 at j = 2909: u = 27811 + 2909*131072 = 381316259, B = 219638165266, arrivals 171/179. -/
theorem cell16_arrivals :
    iter 171 219638165266 = 1 ∧ iter 179 1976743487393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219638165266 ↔ P 1976743487393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 219638165266 = iter 178 1976743487393 := by
  decide +kernel
/-- Cell 17 at j = 2909: u = 224419 + 2909*262144 = 762801315, B = 439373557522, arrivals 172/237. -/
theorem cell17_arrivals :
    iter 172 439373557522 = 1 ∧ iter 237 3954362017697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439373557522 ↔ P 3954362017697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 439373557522 ≠ iter k 3954362017697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2909: u = 93347 + 2909*524288 = 1525247139, B = 878542352146, arrivals 238/238. -/
theorem cell18_arrivals :
    iter 238 878542352146 = 1 ∧ iter 238 7906881169313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878542352146 ↔ P 7906881169313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 70922. -/
theorem cell18_meet : iter 125 878542352146 = iter 125 7906881169313 := by
  decide +kernel
/-- Cell 28 at j = 2909: u = 409824419 + 2909*452984832 = 1318142700707, B = 759250195607314, arrivals 289/186. -/
theorem cell28_arrivals :
    iter 289 759250195607314 = 1 ∧ iter 186 6833251760465825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759250195607314 ↔ P 6833251760465825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 759250195607314 ≠ iter k 6833251760465825 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2909: [2, 3, 5, 10, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13408786 ≠ iter k 120679073 ∧
    iter k 26815762 ≠ iter k 241341857 ∧
    iter k 107239186 ≠ iter k 965152673 ∧
    iter k 3431690002 ≠ iter k 30885210017 ∧
    iter k 6863875858 ≠ iter k 61774882721 ∧
    iter k 439373557522 ≠ iter k 3954362017697 ∧
    iter k 759250195607314 ≠ iter k 6833251760465825 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2909
