import Collatz.Community.Ledger.PureParityWordOrbit

namespace CollatzConjecture.PureSynchronizedOffsetContact
open Function PureParitySuffixBounds PureParityWordOrbit

private theorem nineTimesPow {r a : ℕ} (bound : r+2 ≤ a) :
    9*(3:ℕ)^r ≤ 3^a := by
  calc
    _ = (3:ℕ)^(r+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) bound

private theorem triplePow {a b : ℕ} (less : a < b) :
    3*(3:ℕ)^a ≤ 3^b := by
  calc
    _ = (3:ℕ)^(a+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- At the same post-exit clock a donor can have a sizable initial deficit.
Equality still forces the leading ternary exponents to agree, after which
the donor deficit is bounded by the number of even steps in its word. -/
theorem contact (r e f m : ℕ) (eh : r+2 ≤ e) (fh : r+2 ≤ f)
    (positive : 0 < m) (small : 5*m ≤ 3*(3:ℕ)^f)
    (hit : shortcutStep^[r] (3^e-1) = shortcutStep^[r] (3^f-m)) :
    let p := orbitWord r (3^e-1)
    let d := orbitWord r (3^f-m)
    e+oddCount p = f+oddCount d ∧ m ≤ 2^(r-oddCount d) := by
  let p := orbitWord r (3^e-1)
  let d := orbitWord r (3^f-m)
  let a := e+oddCount p
  let b := f+oddCount d
  let scale := (3:ℕ)^oddCount d
  let deficit := scale*(m-1)
  let jp := intercept p
  let jd := intercept d
  have pa : r+2 ≤ a := by unfold a; omega
  have db : r+2 ≤ b := by unfold b; omega
  have mfit : m ≤ (3:ℕ)^f := by omega
  have onefit : 1 ≤ (3:ℕ)^e := Nat.succ_le_of_lt (by positivity)
  have left := scaledOrbit r (3^e-1)
  have right := scaledOrbit r (3^f-m)
  change _ = 3^oddCount p*((3:ℕ)^e-1+1)+jp at left
  change _ = scale*((3:ℕ)^f-m+1)+jd at right
  rw [Nat.sub_add_cancel onefit, ← pow_add, add_comm (oddCount p) e, hit] at left
  change _ = (3:ℕ)^a+jp at left
  have balance : (3:ℕ)^a + jp + deficit = 3^b + jd := by
    have sum : (3:ℕ)^f-m+1+(m-1) = 3^f := by omega
    calc
      _ = (scale*((3:ℕ)^f-m+1)+jd) + deficit := by rw [← right, left]
      _ = scale*((3:ℕ)^f-m+1+(m-1)) + jd := by unfold deficit; ring
      _ = _ := by rw [sum]; unfold scale b; rw [← pow_add, add_comm (oddCount d) f]
  have zp : 9*jp < (3:ℕ)^a := by
    have bound : jp < (3:ℕ)^r := by
      have h := interceptLt p
      rw [show p.length = r from wordLength r _] at h
      exact h
    have wide := nineTimesPow pa
    omega
  have zd : 9*jd < (3:ℕ)^b := by
    have bound : jd < (3:ℕ)^r := by
      have h := interceptLt d
      rw [show d.length = r from wordLength r _] at h
      exact h
    have wide := nineTimesPow db
    omega
  have sz : 5*deficit ≤ 3*(3:ℕ)^b := by
    have mul := Nat.mul_le_mul_left scale (show 5*(m-1) ≤ 3*(3:ℕ)^f by omega)
    calc
      _ = scale*(5*(m-1)) := by unfold deficit; ring
      _ ≤ scale*(3*(3:ℕ)^f) := mul
      _ = _ := by unfold scale b; rw [pow_add]; ring
  have same : a = b := by
    rcases lt_trichotomy a b with less | eq | more
    · have sep := triplePow less
      omega
    · exact eq
    · have sep := triplePow more
      omega
  rw [same] at balance
  have order : deficit ≤ jd := by omega
  have len : d.length = r := wordLength r _
  have upper := (interceptBounds d).2
  change jd+scale ≤ scale*2^(d.length-oddCount d) at upper
  rw [len] at upper
  have product : scale*m ≤ scale*2^(r-oddCount d) := by
    calc
      _ = deficit+scale := by
        unfold deficit
        calc
          _ = scale*(m-1+1) := congrArg (scale * ·) (by omega)
          _ = _ := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ jd+scale := Nat.add_le_add_right order _
      _ ≤ _ := upper
  have step : m ≤ 2^(r-oddCount d) := by
    by_contra! fail
    have pos : 0 < scale := by unfold scale; positivity
    have impossible := Nat.mul_lt_mul_of_pos_left fail pos
    omega
  exact ⟨same, step⟩

#print axioms contact
end CollatzConjecture.PureSynchronizedOffsetContact
