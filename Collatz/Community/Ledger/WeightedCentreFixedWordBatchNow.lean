import Collatz.Community.Ledger.WeightedCentreNegativeCycleElevenNow

namespace CollatzConjecture.WeightedCentreFixedWordBatchNow
open Function
open PreparedDebtConstructiveNow (S)
open WeightedCentreCompatibleSeedPhaseNow
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- One arbitrary prescribed affine word with a negative rational fixed
centre that is an integer. It transfers positive inputs, not negative
iterates. The exact carry equation is the only word hypothesis. -/
theorem one_lap (w : List Bool) (b z : ℕ)
    (hb : b < 2^w.length) (hz : 0 < z)
    (hfix : S w + 2^w.length*b = 3^w.count true*b)
    (hscale : 2^w.length ≤ 3^w.count true) :
    shortcutStep^[w.length] (2^w.length*z-b) = 3^w.count true*z-b ∧
    shortcutOddCount w.length (2^w.length*z-b) = w.count true := by
  have ha : b ≤ 2^w.length*z := by
    calc
      b ≤ 2^w.length := hb.le
      _ = 2^w.length*1 := by simp
      _ ≤ 2^w.length*z := Nat.mul_le_mul_left _ (by omega)
  have hc : b ≤ 3^w.count true*z :=
    ha.trans (Nat.mul_le_mul_right _ hscale)
  have hX : (2^w.length*z-b)+b = 2^w.length*z := Nat.sub_add_cancel ha
  have hY : (3^w.count true*z-b)+b = 3^w.count true*z := Nat.sub_add_cancel hc
  have hcleared :
      3^w.count true*(2^w.length*z-b)+S w =
      2^w.length*(3^w.count true*z-b) := by
    have h :
        (3^w.count true*(2^w.length*z-b)+S w)+2^w.length*b =
        2^w.length*(3^w.count true*z-b)+2^w.length*b := by
      calc
        _ = 3^w.count true*((2^w.length*z-b)+b) := by
          rw [Nat.add_assoc, hfix]
          ring
        _ = 2^w.length*(3^w.count true*z) := by rw [hX]; ring
        _ = 2^w.length*((3^w.count true*z-b)+b) := congrArg (fun k : ℕ => 2^w.length*k) hY.symm
        _ = _ := by ring
    exact Nat.add_right_cancel h
  exact ⟨shortcutIterate_of_prescribedWord hcleared, prescribed_count hcleared⟩

/-- Repeat the same actual word any number of times on its whole
centered positive affine family, retaining odd count as well as clock. -/
theorem batch (w : List Bool) (b : ℕ)
    (hb : b < 2^w.length)
    (hfix : S w + 2^w.length*b = 3^w.count true*b)
    (hscale : 2^w.length ≤ 3^w.count true) :
    ∀ n z : ℕ, 0<z →
      shortcutStep^[w.length*n] (2^(w.length*n)*z-b) =
        3^(w.count true*n)*z-b ∧
      shortcutOddCount (w.length*n) (2^(w.length*n)*z-b) =
        w.count true*n := by
  intro n
  induction n with
  | zero =>
    intro z hz
    simp [shortcutOddCount]
  | succ n ih =>
    intro z hz
    have hz1 : 0 < 2^(w.length*n)*z := by positivity
    have hz2 : 0 < 3^w.count true*z := by positivity
    obtain ⟨hit,cnt⟩ := one_lap w b (2^(w.length*n)*z) hb hz1 hfix hscale
    obtain ⟨hit',cnt'⟩ := ih (3^w.count true*z) hz2
    have eX : 2^(w.length*(n+1))*z-b =
        2^w.length*(2^(w.length*n)*z)-b := by
      rw [Nat.mul_succ,pow_add]
      congr 1 <;> ring
    have eM : 3^w.count true*(2^(w.length*n)*z)-b =
        2^(w.length*n)*(3^w.count true*z)-b := by congr 1 <;> ring
    have eY : 3^(w.count true*n)*(3^w.count true*z)-b =
        3^(w.count true*(n+1))*z-b := by
      rw [Nat.mul_succ,pow_add]
      congr 1 <;> ring
    constructor
    · rw [eX,Nat.mul_succ,iterate_add_apply,hit,eM,hit',eY]
    · rw [eX,show w.length*(n+1)=w.length+w.length*n by rw [Nat.mul_succ];omega,
          shortcutOddCount_iterate_add, cnt,hit,eM,cnt',Nat.mul_succ]
      omega

#print axioms one_lap
#print axioms batch
end CollatzConjecture.WeightedCentreFixedWordBatchNow
