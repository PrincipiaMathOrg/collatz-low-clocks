import Collatz.Community.Ledger.DirectCentreCarryNow

namespace CollatzConjecture.WeightedCentreResidualNow
open Function
open DirectCentreCarryNow (centreNum actual_shift)
open PreparedDebtConstructiveNow (actualWord actualWord_identity)
set_option maxHeartbeats 4000000

/-- The exact cleared residual of two shifted-coordinate centres.
The 9 weight belongs inside the common ternary factor. -/
def raw (L U : List Bool) : ℤ :=
  9 * (2:ℤ)^L.length - 9 * (centreNum L : ℤ) + (centreNum U : ℤ)

theorem raw_prepend (L U : List Bool) (l u : Bool)
    (hlen : L.length = U.length) :
    raw (l::L) (u::U) =
      2 * raw L U - (if l then 0 else (3:ℤ)^(L.count true+2)) +
        (if u then 0 else (3:ℤ)^U.count true) := by
  cases l <;> cases u <;>
    simp [raw,centreNum,pow_succ] <;> ring

/-- The integer identity is valid at any actual equal-length suffixes,
without a same-donor or equal-odd-count hypothesis. -/
theorem actual_raw (j x y B : ℕ)
    (hx : shortcutStep^[j] x = B)
    (hy : shortcutStep^[j] y + 1 = 9*B) :
    raw (actualWord j x) (actualWord j y) =
      (3:ℤ)^(shortcutOddCount j x+2)*(x+1) -
      (3:ℤ)^shortcutOddCount j y*(y+1) := by
  have hL := actual_shift j x
  have hU := actual_shift j y
  rw [hx] at hL
  rw [hy] at hU
  have hL' := congrArg (fun n : ℕ => (n : ℤ)) hL
  have hU' := congrArg (fun n : ℕ => (n : ℤ)) hU
  push_cast at hL' hU'
  obtain ⟨hl,_,_⟩ := actualWord_identity j x
  unfold raw
  rw [hl,pow_succ,pow_succ]
  nlinarith only [hL',hU']

/-- Arithmetic divisibility of the weighted residual is exact. -/
theorem actual_factor (j x y B : ℕ)
    (hx : shortcutStep^[j] x = B)
    (hy : shortcutStep^[j] y + 1 = 9*B) :
    ∃ D : ℤ,
      raw (actualWord j x) (actualWord j y) =
      (3:ℤ)^(min (shortcutOddCount j x+2) (shortcutOddCount j y))*D := by
  rw [actual_raw j x y B hx hy]
  let A := shortcutOddCount j x+2
  let b := shortcutOddCount j y
  change ∃ D : ℤ, 3^A*(x+1)-3^b*(y+1)=3^(min A b)*D
  by_cases h : A ≤ b
  · rw [min_eq_left h]
    refine ⟨(x:ℤ)+1-3^(b-A)*((y:ℤ)+1),?_⟩
    have he : b = A+(b-A) := by omega
    rw [show (3:ℤ)^b=3^A*3^(b-A) by rw [←pow_add,←he]]
    ring
  · have h' : b ≤ A := by omega
    rw [min_eq_right h']
    refine ⟨3^(A-b)*((x:ℤ)+1)-((y:ℤ)+1),?_⟩
    have he : A = b+(A-b) := by omega
    rw [show (3:ℤ)^A=3^b*3^(A-b) by rw [←pow_add,←he]]
    ring

/-- Recover the local change in the unnormalized residual from an
integer previous factor. The next factor need only be integral. -/
theorem normalized_prepend (L U : List Bool) (l u : Bool) (D D' : ℤ)
    (hlen : L.length = U.length)
    (hD : raw L U = (3:ℤ)^(min (L.count true+2) (U.count true))*D)
    (hD' : raw (l::L) (u::U) =
      (3:ℤ)^(min ((l::L).count true+2) ((u::U).count true))*D') :
    (3:ℤ)^(min ((l::L).count true+2) ((u::U).count true))*D' =
      2*((3:ℤ)^(min (L.count true+2) (U.count true))*D) -
      (if l then 0 else (3:ℤ)^(L.count true+2)) +
      (if u then 0 else (3:ℤ)^U.count true) := by
  rw [←hD',raw_prepend L U l u hlen,hD]

#print axioms raw_prepend
#print axioms actual_raw
#print axioms actual_factor
#print axioms normalized_prepend
end CollatzConjecture.WeightedCentreResidualNow
