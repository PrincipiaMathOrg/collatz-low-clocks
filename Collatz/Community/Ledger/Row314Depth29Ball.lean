import Collatz.Community.Ledger.Row314Closed

/-! Two height-six gates in row 224 pay the entire depth-29 ball around
the row-314 centre `278/3` at `Row314Closed.weight`. -/
namespace CollatzConjecture.Row314Depth29Ball

open MenuGateCertificates (Leaf Buy)
open Row314NearEightyTwo.Ball (menu)
open ThreeCompanionSevenRank (Cheap7)
open ThreeLowPairRank (Q)
open Row314Closed (level levels weight)
open private buy own_low from Collatz.Community.Ledger.Row314Closed

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def leaf : Leaf :=
  ⟨82, 288, 139188755, 536870912, 34,
    [⟨⟨270582947092, 1043677052928⟩, 32, false⟩,
     ⟨⟨541165886740, 2087354105856⟩, 33, false⟩]⟩

theorem valid : leaf.Valid menu := by decide +kernel

def caller (k : ℕ) := 82 + 288 * (139188755 + 536870912 * k)

/-- Both gates fit even within fourteen times the physical caller. -/
theorem helper_bounds (k : ℕ) :
    270582947092 + 1043677052928*k ≤ 14*caller k ∧
    541165886740 + 2087354105856*k ≤ 14*caller k := by
  unfold caller
  constructor <;> omega

private theorem caller_level (k : ℕ) : level (caller k) = 5 := by
  have full : ¬Cheap7 (caller k) := by
    unfold Cheap7 caller
    rintro (⟨row, _⟩ | ⟨row, _⟩ | ⟨_, _, _, outside⟩)
    · omega
    · omega
    · apply outside
      omega
  exact levels.full _ (Or.inl full)

/-- The two gates can both be bought with the original caller's induction hypothesis. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith weight P (caller k)) : Q P (caller k) := by
  apply Leaf.pays (l := leaf) inv valid k
  change Buy P menu (caller k)
  intro c cheap six other pos phase size
  refine buy (b := caller k) (c := c)
    (Or.inr (Or.inr (by unfold caller; omega))) (by unfold caller; omega)
    ?_ cheap six pos phase size below
  rw [caller_level]
  exact lt_of_le_of_lt (own_low cheap six other) (by decide : 1 < 5)

private theorem address {h : ℕ} (pos : 0 < h) (deep : 2^29 ∣ 27*h-1) :
    ∃ k, h = 139188755 + 536870912*k := by
  have phase : 1 ≡ 27*h [MOD 536870912] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 27*h)).2 deep
  have inverse : 139188755*27 ≡ 1 [MOD 536870912] := by decide
  have left := phase.mul_left 139188755
  rw [Nat.mul_one, ← Nat.mul_assoc] at left
  have right := inverse.mul_right h
  rw [Nat.one_mul] at right
  have residue : h % 536870912 = 139188755 := (left.trans right).symm
  exact ⟨h / 536870912, by rw [← residue, Nat.mod_add_div]⟩

/-- The divisibility form used in the shell decomposition. With natural
subtraction the hypothesis also holds at `h = 0`; the existing class at 82 pays it. -/
theorem pay_of_dvd {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (deep : 2^29 ∣ 27*h-1)
    (below : TriplingAgreementBelowWith weight P (82+288*h)) : Q P (82+288*h) := by
  rcases Nat.eq_zero_or_pos h with rfl | pos
  · exact Row314Closed.classF inv 0 below
  obtain ⟨k, rfl⟩ := address pos deep
  exact pay inv k below

#print axioms valid
#print axioms pay_of_dvd
end CollatzConjecture.Row314Depth29Ball
