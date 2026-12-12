import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains

/-! # Exact price of the terminal row source on iterated twelve-step returns

The affine law for a single return is 2187 C + 482 = 2048 B.
After 207 returns, the terminal source 4C−1 is inside the original
parent's interval, and the ordinary route to 9B−1 fits its bit horizon.
Through 206 returns the very same source is still outside the interval.
-/
namespace CollatzConjecture.OriginalRowZeroPrimitiveCutoff

open Function
open OriginalSinglePairReduction (upper)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep

def Balance (r B C : ℕ) : Prop := 2187^r*(139*C+482)=2048^r*(139*B+482)

private theorem long_ratio {r : ℕ} (long : 207≤r) : 786436*2048^r≤2187^r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le long
  have base : 786436*2048^207≤2187^207 := by decide +kernel
  have growth := Nat.pow_le_pow_left (by decide : 2048≤2187) s
  simpa only [pow_add,Nat.mul_assoc] using Nat.mul_le_mul base growth

private theorem short_ratio {r : ℕ} (short : r≤206) : 2187^r≤750000*2048^r := by
  let s:=206-r
  have total : r+s=206 := by dsimp [s];omega
  have base : 2187^206≤750000*2048^206 := by decide +kernel
  apply Nat.le_of_mul_le_mul_right (c:=(2048:ℕ)^s) _ (by positivity)
  calc
    2187^r*2048^s ≤ 2187^r*2187^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2187^206 := by rw [←pow_add,total]
    _ ≤ 750000*2048^206 := base
    _ = 750000*2048^r*2048^s := by rw [←total,pow_add,Nat.mul_assoc]

/-- A sharp cutoff for this specific source, uniformly in the parent. -/
theorem price_iff {r B C : ℕ} (balance : Balance r B C) (row : 154≤C) :
    196609*(4*C-1)≤B ↔ 207≤r := by
  change 2187^r*(139*C+482)=2048^r*(139*B+482) at balance
  constructor
  · intro affordable
    by_contra! short
    have scaled := Nat.mul_le_mul_right (139*C+482) (short_ratio (by omega : r≤206))
    rw [balance, Nat.mul_right_comm 750000 (2048^r) (139*C+482),
      Nat.mul_comm (750000*(139*C+482)) (2048^r)] at scaled
    have bound := Nat.le_of_mul_le_mul_left scaled (by positivity : 0<(2048:ℕ)^r)
    omega
  · intro long
    have scaled := Nat.mul_le_mul_right (139*C+482) (long_ratio long)
    rw [balance, Nat.mul_right_comm 786436 (2048^r) (139*C+482),
      Nat.mul_comm (786436*(139*C+482)) (2048^r)] at scaled
    have bound := Nat.le_of_mul_le_mul_left scaled (by positivity : 0<(2048:ℕ)^r)
    omega

/-- Whenever that source pays, the full incoming time is already inside the
historical clock. This follows from divisibility of the centered parent. -/
theorem horizon {r B C : ℕ} (balance : Balance r B C) (long : 207≤r) :
    11*r+2≤B.log2+1 := by
  have divisible : 2187^r ∣ 2048^r*(139*B+482) := ⟨139*C+482,balance.symm⟩
  have cop := (by decide : Nat.Coprime 2187 2048).pow r r
  have actual := cop.dvd_of_dvd_mul_left divisible
  have lower := Nat.le_of_dvd (by omega : 0<139*B+482) actual
  have growth := long_ratio long
  have nonzero : 0<(2048:ℕ)^r := by positivity
  have size : 2^(11*r+1)≤B := by
    rw [pow_succ,pow_mul,show (2:ℕ)^11=2048 by decide]
    omega
  have bp : 0<B := (by positivity : 0<(2:ℕ)^(11*r+1)).trans_le size
  have logBound:=(Nat.le_log2 bp.ne').mpr size
  omega

/-- The terminal incoming path is a legal full-horizon inverse witness. -/
theorem terminal {r B C : ℕ} (balance : Balance r B C) (long : 207≤r) (row : 154≤C)
    (hit : T^[11*r] (upper C)=upper B) :
    ∃ y>0, 196609*y≤B ∧ ∃ j≤B.log2+1, T^[j] y=9*B-1 := by
  refine ⟨4*C-1,by omega,(price_iff balance row).mpr long,11*r+2,horizon balance long,?_⟩
  rw [iterate_add_apply]
  change T^[11*r] (T^[2] (OriginalRowZeroInheritedCallback.rowSource C))=upper B
  rw [OriginalRowZeroInheritedCallback.source_upper,hit]

private theorem pass {B : ℕ} (profile : B%144=10)
    (upperPath : ∃ y>0, 196609*y≤B ∧ ∃ j≤B.log2+1, T^[j] y=9*B-1)
    (lower : ResistantTwoBlockNative.forwardCheck B B=true ∨
      TriplingShortAncestorResidual.search B (B.log2+1) B=true) : ¬Residual4 B := by
  obtain ⟨y,yp,fee,j,time,visit⟩:=upperPath
  have row : 10+144*(B/144)=B := by omega
  have path : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1)=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨y,j,yp,fee,time,visit⟩
  rcases lower with f|s
  · have upperShort : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=true :=
      (TriplingShortAncestorResidual.shortAncestor_iff ..).mpr ⟨y,j,yp,fee,time,visit⟩
    have ext : TriplingShortAncestorResidual.extended (B/144)=true := by
      unfold TriplingShortAncestorResidual.extended
      simp only [row,f,upperShort,Bool.true_and,Bool.or_true]
    change ¬TriplingFullHorizonResidual.test4 (B/144)=false
    delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    simp [ext]
  · have both : TriplingFullHorizonResidual.fullPair (B/144)=true := by
      delta TriplingFullHorizonResidual.fullPair
      simp only [row,s,path,Bool.true_and]
    change ¬TriplingFullHorizonResidual.test4 (B/144)=false
    delta TriplingFullHorizonResidual.test4
    simp [both]

/-- In the fourth residual, a long primitive return can coexist only with
failure of both lower wallet searches. -/
theorem residual_lower {r B C : ℕ} (balance : Balance r B C) (long : 207≤r)
    (row : 154≤C) (profile : B%144=10) (hit : T^[11*r] (upper C)=upper B) (res : Residual4 B) :
    ResistantTwoBlockNative.forwardCheck B B=false ∧
      TriplingShortAncestorResidual.search B (B.log2+1) B=false := by
  have excluded := pass profile (terminal balance long row hit)
  constructor <;> rw [Bool.eq_false_iff] <;> intro h
  · exact excluded (Or.inl h) res
  · exact excluded (Or.inr h) res

/-- On every realized primitive chain the price threshold is exact.
At and beyond it, the funded lower arm and the terminal source discharge
the original fourth-residual test. -/
theorem chain {r B Z : ℕ} (h : OriginalRowZeroPrimitiveChains.Chain r B Z) :
    (196609*(4*Z-1)≤B ↔ 207≤r) ∧ (207≤r → ¬Residual4 B) := by
  have mass : Balance r B Z := h.balance
  refine ⟨price_iff mass h.last.large,?_⟩
  intro long residual
  have time := horizon mass long
  have no := (residual_lower mass long h.last.large h.first.profile h.upper_return residual).1
  have yes : ResistantTwoBlockNative.forwardCheck B B=true := by
    simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨118,by omega,h.first.lower.1,h.first.lower.2.le⟩
  simp [yes] at no

/-- Every prescribed number of consecutive returns occurs on arbitrarily
large actual sparse parents, with the exact price cutoff above. -/
theorem cofinal (r L : ℕ) : ∃ B>L, ∃ Z>L, OriginalRowZeroPrimitiveChains.Chain r B Z ∧
    (196609*(4*Z-1)≤B ↔ 207≤r) ∧ (207≤r → ¬Residual4 B) := by
  obtain ⟨B,Z,big,large,h,_⟩:=OriginalRowZeroPrimitiveChains.cofinal r L
  exact ⟨B,big,Z,large,h,chain h⟩

#print axioms price_iff
#print axioms horizon
#print axioms residual_lower
#print axioms cofinal
end CollatzConjecture.OriginalRowZeroPrimitiveCutoff
