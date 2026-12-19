import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper

/-!
# Cell-15 dyadic Kept payment on the `699858423 mod 967458816` class (two Interior helpers)

From `@ryansandford`'s `n-fccced4aa4`: at `q = 699858423 + 967458816*(356 + 1024*n)` the caller
`B = Original54Crossed.B 15 q` is bought through two live nonraised companion-five helpers
`H1 = b4608_2738[5]` and `H2 = b4608_2738[3]` (Interior gates, hence `LowDonors`, hence
`Floor`, hence fee `1`), with contacts
`T^36 (9B-1) = T^59 H1`, `T^59 (9H1-1) = T^63 H2`, `T^46 B = T^73 (9H2-1)`,
at both `Row314MiddleFootprints.weight L` and `Row314ShieldFloor.joint L`, using only original
`Below` at `B` (no comparison between `H1` and `H2`).
-/

namespace CollatzConjecture.Row314Cell15DyadicInterior
open ThreeLowPairRank (Q)
open Original54HeightOneBook (pair)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

section Helpers

private theorem inv_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by rw [Function.iterate_succ_apply']; exact (inv_iter inv k n).trans (inv _)

private theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hx := inv_iter inv i x
  have hy := inv_iter inv j y
  rw [h] at hx
  exact hx.trans hy.symm

/-- Chain purchase through two helpers: `9B-1 ~ H1`, `9H1-1 ~ H2`, `9H2-1 ~ B`.
Uses only original `Below` at `B`. -/
theorem buy_chain {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B H1 H2 i1 j1 i2 j2 i3 j3 : ℕ}
    (p1 : 0 < H1) (r1 : H1 % 9 = 1) (w1 : W H1 < W B)
    (p2 : 0 < H2) (r2 : H2 % 9 = 1) (w2 : W H2 < W B)
    (c1 : shortcutStep^[i1] (9 * B - 1) = shortcutStep^[j1] H1)
    (c2 : shortcutStep^[i2] (9 * H1 - 1) = shortcutStep^[j2] H2)
    (c3 : shortcutStep^[i3] B = shortcutStep^[j3] (9 * H2 - 1))
    (below : TriplingAgreementBelowWith W P B) : Q P B := by
  have e1 : P (9 * B - 1) ↔ P H1 := meet inv c1
  have e2 : P (9 * H1 - 1) ↔ P H2 := meet inv c2
  have e3 : P B ↔ P (9 * H2 - 1) := meet inv c3
  have q1 : P H1 ↔ P (9 * H1 - 1) := below H1 p1 r1 w1
  have q2 : P H2 ↔ P (9 * H2 - 1) := below H2 p2 r2 w2
  exact e3.trans (q2.symm.trans (e2.symm.trans (q1.symm.trans e1.symm)))

/-- Middle fee of a nonraised companion-five parent in `LowDonors`: `1`. -/
theorem low_fee {y : ℕ} (five : y % 2304 = 2098) (nr : ¬Row314OwnThreeFourFive.Raised y)
    (low : LowDonors y) : Row314MiddleRaise.price Row314MiddleFootprints.Allowed y = 1 := by
  rw [Row314MiddleRaise.at_floor (Or.inl low), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.of_A grade five nr low

/-- The same at the ShieldFloor joint price. -/
theorem joint_low_fee {y : ℕ} (five : y % 2304 = 2098) (nr : ¬Row314OwnThreeFourFive.Raised y)
    (low : LowDonors y) : Row314ShieldFloor.price' Row314MiddleFootprints.Allowed y = 1 := by
  rw [Row314ShieldFloor.at_floor (Or.inl low), Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.of_A grade five nr low

/-- Strict comparison at an open-314 weight: fee-one helper below `2^65 x` against a caller of fee
`≥ 2^65`. -/
theorem wlt1 {L M : ℕ} {p : ℕ → ℕ} {x d : ℕ} (lx : ThreeRow224Price.Live x) (rx : x % 288 = 82)
    (ld : ThreeRow224Price.Live d) (rd : d % 288 = 82) (hd : p d = 1) (hx : 2^65 ≤ p x)
    (size : d < 36893488147419103232 * x) :
    ThreeRow314Price.weight L p M d < ThreeRow314Price.weight L p M x := by
  rw [ThreeRow314Price.at_open314 ld rd, ThreeRow314Price.at_open314 lx rx, hd, Nat.one_mul]
  have h65 : (2:ℕ)^65 = 36893488147419103232 := by norm_num
  rw [h65] at hx
  exact size.trans_le (Nat.mul_le_mul_right _ hx)

theorem live_five {y : ℕ} (five : y % 2304 = 2098) : ThreeRow224Price.Live y := by
  rw [show y = 2098 + 2304 * (y / 2304) by omega]; exact Original54CrossedRank.h2live _

end Helpers

def b (m : ℕ) : ℕ := 13027662458110499122 + 37396835774521933824 * m
def h1 (m : ℕ) : ℕ := 12142661501933934030765874 + 34856377305871210027941888 * m
def h2 (m : ℕ) : ℕ := 15736889306506378503872574514 + 45173864988409088196212686848 * m

theorem b_eq (m : ℕ) :
    b m = Original54Crossed.B 15 (699858423 + 967458816 * (356 + 1024 * m)) := by
  show _ = 27154738 + 37748736 * (699858423 + 967458816 * (356 + 1024 * m))
  dsimp only [b]; ring

private theorem pair1 :
    pair 36 59 (9 * 13027662458110499122 - 1) 12142661501933934030765874
      (9 * 37396835774521933824) 34856377305871210027941888 := by decide +kernel

private theorem pair2 :
    pair 59 63 (9 * 12142661501933934030765874 - 1) 15736889306506378503872574514
      (9 * 34856377305871210027941888) 45173864988409088196212686848 := by decide +kernel

private theorem pair3 :
    pair 46 73 13027662458110499122 (9 * 15736889306506378503872574514 - 1)
      37396835774521933824 (9 * 45173864988409088196212686848) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[36] (9 * b m - 1) = shortcutStep^[59] (h1 m) ∧
    shortcutStep^[59] (9 * h1 m - 1) = shortcutStep^[63] (h2 m) ∧
    shortcutStep^[46] (b m) = shortcutStep^[73] (9 * h2 m - 1) := by
  have lin (a c : ℕ) (non : 0 < a) : 9 * (a + c * m) - 1 = (9 * a - 1) + (9 * c) * m := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  dsimp only [b, h1, h2]
  rw [lin 13027662458110499122 37396835774521933824 (by norm_num),
    lin 12142661501933934030765874 34856377305871210027941888 (by norm_num),
    lin 15736889306506378503872574514 45173864988409088196212686848 (by norm_num)]
  exact ⟨lift pair1 m, lift pair2 m, lift pair3 m⟩

private theorem g5_mem :
    (Row314JointInterior.b4608_2738[5]'(by decide)) ∈ Row314JointInterior.b4608_2738 :=
  List.getElem_mem _
private theorem g5_form :
    (Row314JointInterior.b4608_2738[5]'(by decide)).gate.form.slope = 19327352832 ∧
    (Row314JointInterior.b4608_2738[5]'(by decide)).gate.form.constant = 50139905842 := by
  decide +kernel
private theorem g3_mem :
    (Row314JointInterior.b4608_2738[3]'(by decide)) ∈ Row314JointInterior.b4608_2738 :=
  List.getElem_mem _
private theorem g3_form :
    (Row314JointInterior.b4608_2738[3]'(by decide)).gate.form.slope = 25048249270272 ∧
    (Row314JointInterior.b4608_2738[3]'(by decide)).gate.form.constant = 64981317973042 := by
  decide +kernel

/-- `H1` lies on the Interior gate `b4608_2738[5]` (at parameter `628263042925851 + 1803473947459584 m`). -/
theorem low1 (m : ℕ) : LowDonors (h1 m) := by
  refine Or.inr (Or.inl ⟨_, .b4608_2738Path, _, g5_mem, ?_⟩)
  rw [g5_form.1, g5_form.2]; dsimp only [h1]; omega

/-- `H2` lies on the Interior gate `b4608_2738[3]` (same parameter). -/
theorem low2 (m : ℕ) : LowDonors (h2 m) := by
  refine Or.inr (Or.inl ⟨_, .b4608_2738Path, _, g3_mem, ?_⟩)
  rw [g3_form.1, g3_form.2]; dsimp only [h2]; omega

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by dsimp only [b]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq]; exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb := live_five five
  have f1 : h1 m % 2304 = 2098 := by dsimp only [h1]; omega
  have f2 : h2 m % 2304 = 2098 := by dsimp only [h2]; omega
  have nr1 : ¬Row314OwnThreeFourFive.Raised (h1 m) := by
    unfold Row314OwnThreeFourFive.Raised; dsimp only [h1]; omega
  have nr2 : ¬Row314OwnThreeFourFive.Raised (h2 m) := by
    unfold Row314OwnThreeFourFive.Raised; dsimp only [h2]; omega
  have s1 : h1 m < 36893488147419103232 * b m := by dsimp only [h1, b]; omega
  have s2 : h2 m < 36893488147419103232 * b m := by dsimp only [h2, b]; omega
  have p1 : 0 < h1 m := by dsimp only [h1]; omega
  have r1 : h1 m % 9 = 1 := by dsimp only [h1]; omega
  have p2 : 0 < h2 m := by dsimp only [h2]; omega
  have r2 : h2 m % 9 = 1 := by dsimp only [h2]; omega
  obtain ⟨c1, c2, c3⟩ := contacts m
  constructor
  · intro below
    refine buy_chain inv p1 r1 ?_ p2 r2 ?_ c1 c2 c3 below
    · change ThreeRow314Price.weight L _ _ (h1 m) < ThreeRow314Price.weight L _ _ (b m)
      exact wlt1 lb (by omega) (live_five f1) (by omega) (low_fee f1 nr1 (low1 m))
        (Row314MiddleCrossed2533.caller_fee five nr nf) s1
    · change ThreeRow314Price.weight L _ _ (h2 m) < ThreeRow314Price.weight L _ _ (b m)
      exact wlt1 lb (by omega) (live_five f2) (by omega) (low_fee f2 nr2 (low2 m))
        (Row314MiddleCrossed2533.caller_fee five nr nf) s2
  · intro below
    refine buy_chain inv p1 r1 ?_ p2 r2 ?_ c1 c2 c3 below
    · change ThreeRow314Price.weight L _ _ (h1 m) < ThreeRow314Price.weight L _ _ (b m)
      exact wlt1 lb (by omega) (live_five f1) (by omega) (joint_low_fee f1 nr1 (low1 m))
        (Row314MiddleFull19.joint_caller_fee five nr nf) s1
    · change ThreeRow314Price.weight L _ _ (h2 m) < ThreeRow314Price.weight L _ _ (b m)
      exact wlt1 lb (by omega) (live_five f2) (by omega) (joint_low_fee f2 nr2 (low2 m))
        (Row314MiddleFull19.joint_caller_fee five nr nf) s2

/-- The first dyadic cell-15 Kept payment of `n-fccced4aa4` at the Middle weight. -/
theorem kept15_interior {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L n : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P
      (Original54Crossed.B 15 (699858423 + 967458816 * (356 + 1024 * n)))) :
    Q P (Original54Crossed.B 15 (699858423 + 967458816 * (356 + 1024 * n))) := by
  rw [← b_eq] at below ⊢
  exact (paid inv L n).1 below

/-- The same at `Row314ShieldFloor.joint L`. -/
theorem kept15_interior_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L n : ℕ)
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P
      (Original54Crossed.B 15 (699858423 + 967458816 * (356 + 1024 * n)))) :
    Q P (Original54Crossed.B 15 (699858423 + 967458816 * (356 + 1024 * n))) := by
  rw [← b_eq] at below ⊢
  exact (paid inv L n).2 below

#print axioms kept15_interior
#print axioms kept15_interior_joint
end CollatzConjecture.Row314Cell15DyadicInterior
