import Collatz.Community.Ledger.OneFamilyRow12Normalized84
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Ledger.AllOddExitSwitch

namespace CollatzConjecture.OneFamilyWedgeNormalizedPurchase
open Function
open private shortcutIterate_oddPrefixAffine from Collatz.Ledger.AllOddExitSwitch
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def buyer (s : ℕ) := 11116583590330810+11555266180939776*s
def frontier (s : ℕ) := 144396462497033344+150094635296999121*s

/-- Actual upper arm, using the two ticks from 4B−1 to 9B−1. -/
theorem upper28 (s : ℕ) : shortcutStep^[28] (9*buyer s-1) = frontier s := by
  have idx : 9*buyer s-1 = 100049252312977289+103997395628457984*s := by unfold buyer; omega
  rw [idx]
  exact Row314AffineWordReplay.sound 28 100049252312977289 103997395628457984 144396462497033344 150094635296999121 (by decide +kernel) s

/-- The same actual frontier at the auxiliary head. -/
theorem auxiliary30 (s : ℕ) : shortcutStep^[30] (4*buyer s-1) = frontier s := by
  have idx : 4*buyer s-1 = 44466334361323239+46221064723759104*s := by unfold buyer; omega
  rw [idx]
  exact Row314AffineWordReplay.sound 30 44466334361323239 46221064723759104 144396462497033344 150094635296999121 (by decide +kernel) s

/-- Remove a possibly large common multiple without normalizing its coefficients. -/
private theorem reindex {s r m a b : ℕ} (hr : r < m)
    (h : s + m*a = r + m*b) : ∃ q, s = r + m*q := by
  have le : a ≤ b := by
    by_contra hn
    have next : b+1 ≤ a := by omega
    have step := Nat.mul_le_mul_left m next
    rw [Nat.mul_succ] at step
    omega
  refine ⟨b-a, ?_⟩
  have addsub : a+(b-a)=b := by omega
  have combine : m*a + m*(b-a) = m*b := by rw [← Nat.mul_add, addsub]
  omega

/-- The 74 low bits forced by the shell give one concrete affordable ordinary lower iterate. -/
private theorem lower {s w : ℕ} (divides : frontier s+1 = 18889465931478580854784*w) :
    ∃ z, 0 < z ∧ 196609*z ≤ buyer s ∧ shortcutStep^[102] (buyer s) = z := by
  have decomposition : s + 18889465931478580854784*(45598593437529878+47398005004470230*s) = 17589154513629264669007 + 18889465931478580854784*(5965056638968975217201*w) := by
    calc
      s + 18889465931478580854784*(45598593437529878+47398005004470230*s) = 17589154513629264669007 + 5965056638968975217201*(frontier s+1) := by unfold frontier; ring
      _ = 17589154513629264669007 + 18889465931478580854784*(5965056638968975217201*w) := by rw [divides]; ring
  obtain ⟨q, index⟩ := reindex (by decide +kernel : 17589154513629264669007 < 18889465931478580854784) decomposition
  have idx : buyer s = 203247362302664456360257053700431053242+218272806854028509480902261206505488384*q := by rw [index]; unfold buyer; ring
  refine ⟨776947834464643265979802815395426+834385168331080533771857328695283*q, by positivity, ?_, ?_⟩
  · rw [idx, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add (by decide +kernel) (Nat.mul_le_mul_right q (by decide +kernel))
  · rw [idx]
    exact Row314AffineWordReplay.sound 102 203247362302664456360257053700431053242 218272806854028509480902261206505488384 776947834464643265979802815395426 834385168331080533771857328695283 (by decide +kernel) q

/-- The ordinary comparison at the original variable shell K=74+k. -/
theorem original (s k n t : ℕ) (hn : 0 < n)
    (shell : frontier s+1 = 2^(74+k)*n)
    (unit : 3^(52+k)*n = 11135+19342813113834066795298816*t) :
    OriginalSparseFirstFailure.Callback (buyer s) := by
  have base : frontier s+1 = 18889465931478580854784*(2^k*n) := by
    simpa only [pow_add, show (2 : ℕ)^74 = 18889465931478580854784 by decide +kernel, Nat.mul_assoc] using shell
  obtain ⟨z, hz, pz, hzword⟩ := lower base
  let w : ℕ := 2^(52+k)*n
  have scale : frontier s+1 = 4194304*w := by
    rw [shell]
    change 2^(74+k)*n = 4194304*(2^(52+k)*n)
    rw [show 74+k = 22+(52+k) by omega, pow_add, show (2 : ℕ)^22 = 4194304 by decide +kernel, Nat.mul_assoc]
  have hy : 0 < w-1 := by unfold frontier at scale; omega
  have py : 196609*(w-1) ≤ buyer s := by unfold frontier at scale; unfold buyer; omega
  have yword : shortcutStep^[52+k] (w-1) = 11134+19342813113834066795298816*t := by
    change shortcutStep^[52+k] (2^(52+k)*n-1) = _
    rw [shortcutIterate_oddPrefixAffine _ _ hn, unit]
    omega
  have uword : shortcutStep^[(74+k)+28] (9*buyer s-1) =
      349428098746214+606997971330973752638159745863122944*t := by
    rw [Function.iterate_add_apply, upper28]
    have eqn : frontier s = 2^(74+k)*n-1 := by omega
    rw [eqn, shortcutIterate_oddPrefixAffine _ _ hn]
    have scale3 : 3^(74+k)*n = 31381059609*(3^(52+k)*n) := by
      rw [show 74+k = 22+(52+k) by omega, pow_add, show (3 : ℕ)^22 = 31381059609 by decide +kernel, Nat.mul_assoc]
    rw [scale3, unit]
    omega
  exact OneFamilyRow12Normalized84.original_of_prefixes hy hz py pz hzword yword uword

#print axioms upper28
#print axioms auxiliary30
#print axioms original
end CollatzConjecture.OneFamilyWedgeNormalizedPurchase
