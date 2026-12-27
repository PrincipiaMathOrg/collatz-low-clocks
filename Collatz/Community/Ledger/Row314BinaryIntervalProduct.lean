import Collatz.Community.Ledger.OneFamilySparseBinaryCharge

namespace CollatzConjecture.Row314BinaryIntervalProduct
open OneFamilySparseBinaryCharge (product product_period)
open private hit_or_bound along positive_step from Collatz.Community.Ledger.OneFamilySparseBinaryCharge
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

private def smallTest (i : ℕ) : Bool :=
  decide (shortcutStep^[128] (i+1) = 1 ∨ shortcutStep^[128] (i+1) = 2)

private theorem small_table : (List.range 100).all smallTest = true := by decide +kernel

private theorem small_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a : ℕ} (pa : 0<a) (ha : a≤100) : P a ↔ P 1 := by
  have mem : a-1 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp small_table (a-1) mem
  unfold smallTest at ok
  rw [show a-1+1=a by omega] at ok
  have label := along inv 128 a
  rcases of_decide_eq_true ok with one|two
  · rwa [one] at label
  · rw [two] at label
    exact label.trans (by simpa only [show shortcutStep 2=1 by decide] using inv 2)

theorem label_of_product {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {K B n z : ℕ} (pz : 0<z) (room : K*product n z*z ≤ B*200^n)
    (pay : ∀ a, 0<a → K*a≤B → (P a ↔ P 1)) : P z ↔ P 1 := by
  rcases hit_or_bound 19660900 (le_refl _) n z pz with ⟨a,pa,ha,t,_,e⟩|bound
  · exact (along inv t z).trans (e ▸ small_label inv pa (by omega))
  · have pos (k : ℕ) : 0<shortcutStep^[k] z := by
      induction k with
      | zero => exact pz
      | succ k ih => rw [Function.iterate_succ_apply']; exact positive_step ih
    have scaled : 200^n*(K*shortcutStep^[n] z) ≤ 200^n*B := calc
      _ = K*(200^n*shortcutStep^[n] z) := by ring
      _ ≤ K*(product n z*z) := Nat.mul_le_mul_left _ bound
      _ = K*product n z*z := by ring
      _ ≤ _ := room.trans (Nat.mul_comm ..).le
    exact (along inv n z).trans (pay _ (pos n) (Nat.le_of_mul_le_mul_left scaled (by positivity)))

def Low (K n r : ℕ) : Prop := 8*K*product n (71+243*r) ≤ 200^n ∧
  8*K*product n (623+2187*r) ≤ 200^n

/-- The two five-tick buyer heads keep the complete dyadic coefficient on every lift. -/
theorem physical {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {K : ℕ} (h n r u : ℕ) (form : h=r+2^n*u) (low : Low K n r)
    (pay : ∀ a : ℕ, 0<a → K*a ≤ 82+288*h → (P a ↔ P 1)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  have port (a s : ℕ) : product n (a+s*h) = product n (a+s*r) := by
    rw [show a+s*h=(a+s*r)+2^n*(s*u) by rw [form]; ring,product_period]
  have buy (a s : ℕ) (p : 0<a+s*h) (cap : a+s*h ≤ 8*(82+288*h))
      (score : 8*K*product n (a+s*r) ≤ 200^n) : P (a+s*h) ↔ P 1 := by
    apply label_of_product inv p _ pay (n:=n)
    rw [port]
    calc
      _ ≤ (K*product n (a+s*r))*(8*(82+288*h)) := Nat.mul_le_mul_left _ cap
      _ = (82+288*h)*(8*K*product n (a+s*r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ score
  have lo := buy 71 243 (by omega) (by omega) low.1
  have hi := buy 623 2187 (by omega) (by omega) low.2
  have l := row 82 288 5 71 243 h (by decide) (by decide +kernel)
  have s := row 737 2592 5 623 2187 h (by decide) (by decide +kernel)
  have lower := along inv 5 (82+288*h)
  have upper := along inv 5 (737+2592*h)
  rw [l] at lower
  rw [s] at upper
  rw [show 9*(82+288*h)-1=737+2592*h by omega]
  exact (lower.trans lo).trans (upper.trans hi).symm

#print axioms label_of_product
#print axioms physical
end CollatzConjecture.Row314BinaryIntervalProduct
