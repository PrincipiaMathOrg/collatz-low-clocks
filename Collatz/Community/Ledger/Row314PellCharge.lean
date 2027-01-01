import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314PellCharge

private theorem at_double (x : ℕ) : shortcutStep (2 * x) = x := by
  have he : Even (2 * x) := ⟨x, by omega⟩
  change (if Even (2 * x) then (2 * x) / 2 else (3 * (2 * x) + 1) / 2) = x
  rw [ite_eq_left he]
  omega

/-- The off-diagonal charge relation is a literal pair of ordinary shortcut clocks. -/
theorem pell_steps {j k : ℕ} (hj : Odd j) (hp : 3 * j^2 + 1 = 4 * k^2) (n : ℕ) :
    shortcutStep^[2] (4 * n + j^2) = 3 * n + k^2 := by
  obtain ⟨a, ha⟩ := hj
  have hs : j^2 = 4 * (a^2 + a) + 1 := by rw [ha]; ring
  have hodd : ¬Even (4 * n + j^2) := by
    rintro ⟨b, hb⟩
    omega
  have first : shortcutStep (4 * n + j^2) = 2 * (3 * n + k^2) := by
    change (if Even (4 * n + j^2) then (4 * n + j^2) / 2 else
      (3 * (4 * n + j^2) + 1) / 2) = 2 * (3 * n + k^2)
    rw [ite_eq_right hodd]
    omega
  change shortcutStep (shortcutStep (4 * n + j^2)) = 3 * n + k^2
  rw [first, at_double]

theorem even_steps (j n : ℕ) :
    shortcutStep^[2] (4 * n + 4 * j^2) = n + j^2 := by
  change shortcutStep (shortcutStep (4 * n + 4 * j^2)) = n + j^2
  rw [show 4 * n + 4 * j^2 = 2 * (2 * (n + j^2)) by ring, at_double, at_double]

private theorem at_two_steps {α : Type*} {f : ℕ → α}
    (inv : ∀ a, f a = f (shortcutStep a)) (a : ℕ) : f a = f (shortcutStep^[2] a) :=
  (inv a).trans (inv (shortcutStep a))

theorem pell_label {α : Type*} {f : ℕ → α} (inv : ∀ a, f a = f (shortcutStep a))
    {j k : ℕ} (hj : Odd j) (hp : 3 * j^2 + 1 = 4 * k^2) (n : ℕ) :
    f (4 * n + j^2) = f (3 * n + k^2) := by
  rw [at_two_steps inv (4 * n + j^2), pell_steps hj hp]

theorem even_label {α : Type*} {f : ℕ → α} (inv : ∀ a, f a = f (shortcutStep a))
    (j n : ℕ) : f (4 * n + 4 * j^2) = f (n + j^2) := by
  rw [at_two_steps inv (4 * n + 4 * j^2), even_steps]

section Coefficients

variable {A : Type*} [CommSemiring A]

/-- Centered charge coefficients, including the zeroth coefficient. -/
def charge (R f : ℕ → A) (j n : ℕ) : A := R n * f (n + j^2)

def compressed (d : ℕ) (a : ℕ → A) (n : ℕ) : A := a (d * n)

def expandedThree (a : ℕ → A) (n : ℕ) : A := if 3 ∣ n then a (n / 3) else 0

def old (R f : ℕ → A) (k n : ℕ) : A := R n * f (9 * n + k^2)

private theorem expanded_old (R f : ℕ → A) (k n : ℕ) :
    expandedThree (old R f k) n = expandedThree R n * f (3 * n + k^2) := by
  by_cases hn : 3 ∣ n
  · have heq : 9 * (n / 3) + k^2 = 3 * n + k^2 := by omega
    simp only [expandedThree, ite_eq_left hn, old, heq]
  · simp only [expandedThree, ite_eq_right hn, zero_mul]

/-- U₄ on any even charge yields a whole centered charge section. -/
theorem even_charge (R f : ℕ → A) (four : ∀ n, R (4 * n) = R n)
    (inv : ∀ a, f a = f (shortcutStep a)) (j : ℕ) :
    compressed 4 (charge R f (2 * j)) = charge R f j := by
  funext n
  change R (4 * n) * f (4 * n + (2 * j)^2) = R n * f (n + j^2)
  rw [four, show (2 * j)^2 = 4 * j^2 by ring, even_label inv]

/-- The Pell relation, conditional on precisely the two unmarked D₄ coefficient recurrences. -/
theorem pell_charge (R f : ℕ → A) (four : ∀ n, R (4 * n) = R n)
    (three : ∀ n, R (3 * n) + 3 * expandedThree R n = 4 * R n)
    (inv : ∀ a, f a = f (shortcutStep a)) {j k : ℕ}
    (hj : Odd j) (hp : 3 * j^2 + 1 = 4 * k^2) :
    (fun n => compressed 3 (charge R f k) n + 3 * expandedThree (old R f k) n) =
      (fun n => 4 * compressed 4 (charge R f j) n) := by
  funext n
  change R (3 * n) * f (3 * n + k^2) + 3 * expandedThree (old R f k) n =
      4 * (R (4 * n) * f (4 * n + j^2))
  rw [four, pell_label inv hj hp, expanded_old]
  calc
    _ = (R (3 * n) + 3 * expandedThree R n) * f (3 * n + k^2) := by ring
    _ = _ := by rw [three, mul_assoc]

end Coefficients
end CollatzConjecture.Row314PellCharge
