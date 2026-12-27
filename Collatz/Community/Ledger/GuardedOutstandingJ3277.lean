set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3277.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3277, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3277 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3277.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3277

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










/-- Cell 0 at j = 3277: u = 0 + 3277*2 = 6554, B = 3775186, arrivals 103/217. -/
theorem cell0_arrivals :
    iter 103 3775186 = 1 ∧ iter 217 33976673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3775186 ↔ P 33976673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 216, value 2. -/
theorem cell0_meet : iter 216 3775186 = iter 216 33976673 := by
  decide +kernel
/-- Cell 1 at j = 3277: u = 1 + 3277*4 = 13109, B = 7550866, arrivals 77/245. -/
theorem cell1_arrivals :
    iter 77 7550866 = 1 ∧ iter 245 67957793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7550866 ↔ P 67957793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 244, value 2. -/
theorem cell1_meet : iter 244 7550866 = iter 244 67957793 := by
  decide +kernel
/-- Cell 2 at j = 3277: u = 7 + 3277*8 = 26223, B = 15104530, arrivals 116/78. -/
theorem cell2_arrivals :
    iter 116 15104530 = 1 ∧ iter 78 135940769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15104530 ↔ P 135940769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 15104530 = iter 115 135940769 := by
  decide +kernel
/-- Cell 3 at j = 3277: u = 11 + 3277*16 = 52443, B = 30207250, arrivals 220/163. -/
theorem cell3_arrivals :
    iter 220 30207250 = 1 ∧ iter 163 271865249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30207250 ↔ P 271865249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30207250 ≠ iter k 271865249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3277: u = 19 + 3277*32 = 104883, B = 60412690, arrivals 183/221. -/
theorem cell4_arrivals :
    iter 183 60412690 = 1 ∧ iter 221 543714209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60412690 ↔ P 543714209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 220, value 2. -/
theorem cell4_meet : iter 220 60412690 = iter 220 543714209 := by
  decide +kernel
/-- Cell 5 at j = 3277: u = 3 + 3277*64 = 209731, B = 120805138, arrivals 230/222. -/
theorem cell5_arrivals :
    iter 230 120805138 = 1 ∧ iter 222 1087246241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120805138 ↔ P 1087246241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 229, value 2. -/
theorem cell5_meet : iter 229 120805138 = iter 229 1087246241 := by
  decide +kernel
/-- Cell 6 at j = 3277: u = 99 + 3277*128 = 419555, B = 241663762, arrivals 193/223. -/
theorem cell6_arrivals :
    iter 193 241663762 = 1 ∧ iter 223 2174973857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241663762 ↔ P 2174973857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 222, value 2. -/
theorem cell6_meet : iter 222 241663762 = iter 222 2174973857 := by
  decide +kernel
/-- Cell 7 at j = 3277: u = 35 + 3277*256 = 838947, B = 483233554, arrivals 224/83. -/
theorem cell7_arrivals :
    iter 224 483233554 = 1 ∧ iter 83 4349101985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483233554 ↔ P 4349101985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 483233554 ≠ iter k 4349101985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3277: u = 419 + 3277*512 = 1678243, B = 966668050, arrivals 84/225. -/
theorem cell8_arrivals :
    iter 84 966668050 = 1 ∧ iter 225 8700012449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966668050 ↔ P 8700012449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 966668050 ≠ iter k 8700012449 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3277: u = 675 + 3277*1024 = 3356323, B = 1933242130, arrivals 112/85. -/
theorem cell9_arrivals :
    iter 112 1933242130 = 1 ∧ iter 85 17399179169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1933242130 ↔ P 17399179169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1933242130 ≠ iter k 17399179169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3277: u = 163 + 3277*2048 = 6711459, B = 3865800466, arrivals 235/273. -/
theorem cell10_arrivals :
    iter 235 3865800466 = 1 ∧ iter 273 34792204193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3865800466 ↔ P 34792204193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 272, value 2. -/
theorem cell10_meet : iter 272 3865800466 = iter 272 34792204193 := by
  decide +kernel
/-- Cell 11 at j = 3277: u = 1187 + 3277*4096 = 13423779, B = 7732096786, arrivals 182/228. -/
theorem cell11_arrivals :
    iter 182 7732096786 = 1 ∧ iter 228 69588871073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7732096786 ↔ P 69588871073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 7732096786 = iter 227 69588871073 := by
  decide +kernel
/-- Cell 12 at j = 3277: u = 7331 + 3277*8192 = 26852515, B = 15467048722, arrivals 115/210. -/
theorem cell12_arrivals :
    iter 115 15467048722 = 1 ∧ iter 210 139203438497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15467048722 ↔ P 139203438497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15467048722 ≠ iter k 139203438497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3277: u = 3235 + 3277*16384 = 53693603, B = 30927515410, arrivals 146/184. -/
theorem cell13_arrivals :
    iter 146 30927515410 = 1 ∧ iter 184 278347638689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30927515410 ↔ P 278347638689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 30927515410 = iter 183 278347638689 := by
  decide +kernel
/-- Cell 14 at j = 3277: u = 11427 + 3277*32768 = 107392163, B = 61857885970, arrivals 277/120. -/
theorem cell14_arrivals :
    iter 277 61857885970 = 1 ∧ iter 120 556720973729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61857885970 ↔ P 556720973729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61857885970 ≠ iter k 556720973729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3277: u = 27811 + 3277*131072 = 429550755, B = 247421234962, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 247421234962 = 1 ∧ iter 119 2226791114657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247421234962 ↔ P 2226791114657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 77493845. -/
theorem cell16_meet : iter 37 247421234962 = iter 37 2226791114657 := by
  decide +kernel
/-- Cell 17 at j = 3277: u = 224419 + 3277*262144 = 859270307, B = 494939696914, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 494939696914 = 1 ∧ iter 204 4454457272225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494939696914 ↔ P 4454457272225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 494939696914 = iter 203 4454457272225 := by
  decide +kernel
/-- Cell 18 at j = 3277: u = 93347 + 3277*524288 = 1718185123, B = 989674630930, arrivals 121/262. -/
theorem cell18_arrivals :
    iter 121 989674630930 = 1 ∧ iter 262 8907071678369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989674630930 ↔ P 8907071678369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 989674630930 ≠ iter k 8907071678369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3277: u = 409824419 + 3277*452984832 = 1484841118883, B = 855268484476690, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 855268484476690 = 1 ∧ iter 240 7697416360290209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855268484476690 ↔ P 7697416360290209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 122, value 2272988. -/
theorem cell28_meet : iter 122 855268484476690 = iter 122 7697416360290209 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3277: [3, 7, 8, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30207250 ≠ iter k 271865249 ∧
    iter k 483233554 ≠ iter k 4349101985 ∧
    iter k 966668050 ≠ iter k 8700012449 ∧
    iter k 1933242130 ≠ iter k 17399179169 ∧
    iter k 15467048722 ≠ iter k 139203438497 ∧
    iter k 61857885970 ≠ iter k 556720973729 ∧
    iter k 989674630930 ≠ iter k 8907071678369 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3277
