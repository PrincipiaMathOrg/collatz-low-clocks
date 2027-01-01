import Collatz.Community.Ledger.InverseDebtRectangleCore

/- Inverse-debt rectangle (lean-e61be0fbb845), staged second slice.
   Extension clocks at J = 199: H(K) = 199 + K + 104, R = H + 26,
   giving K = 186 -> (489, 515), K = 366 -> (669, 695),
   K = 651 -> (954, 980), K = 1005 -> (1308, 1334), strictly
   increasing in K. A finite census of 1832 probes whose only
   bounded member is self leaves 1831 non-self probes, none
   bounded; the CRT-chart negation follows for every caller
   different from self. NOT established here: the census itself,
   WalletInverseDebt / WalletActualDebt instantiation, the CRT
   chart identification, or the K-extension checkers.
   Collatz is not proved. -/

namespace CollatzConjecture.InverseDebtExtensionCore

open CollatzConjecture.InverseDebtRectangleCore

/-- Native clock H and raw clock R as functions of K at J = 199. -/
def Hclock (K : ℕ) : ℕ := 199 + K + 104

def Rclock (K : ℕ) : ℕ := Hclock K + 26

theorem extension_clocks :
    (Hclock 161, Rclock 161) = (464, 490) ∧
    (Hclock 186, Rclock 186) = (489, 515) ∧
    (Hclock 366, Rclock 366) = (669, 695) ∧
    (Hclock 651, Rclock 651) = (954, 980) ∧
    (Hclock 1005, Rclock 1005) = (1308, 1334) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem clocks_strictMono : StrictMono Hclock ∧ StrictMono Rclock := by
  constructor <;> intro a b hab <;> simp only [Hclock, Rclock] <;> omega

/-- Census interface: 1832 probes containing self, only self bounded,
    leave exactly 1831 non-self probes and none of them is bounded. -/
theorem census_nonself_card {α : Type} [DecidableEq α]
    (probes : Finset α) (self : α) (hself : self ∈ probes)
    (hcard : probes.card = 1832) :
    (probes.erase self).card = 1831 := by
  rw [Finset.card_erase_of_mem hself, hcard]

theorem census_nonself_not_bounded {α : Type} {bounded : α → Prop}
    {self : α} (honly : ∀ x, bounded x → x = self) :
    ∀ x, x ≠ self → ¬ bounded x :=
  fun x hx => not_bounded_of_only_self honly hx

/-- CRT-chart negation interface: every sufficiently large chart
    caller different from self has no bounded witness. -/
theorem crt_not_bounded {α : Type} {bounded : α → Prop} {self : α}
    (honly : ∀ x, bounded x → x = self) (caller : ℕ → α) (V₀ : ℕ)
    (hne : ∀ v, V₀ ≤ v → caller v ≠ self) :
    ∀ v, V₀ ≤ v → ¬ bounded (caller v) :=
  fun v hv => not_bounded_of_only_self honly (hne v hv)

end CollatzConjecture.InverseDebtExtensionCore
