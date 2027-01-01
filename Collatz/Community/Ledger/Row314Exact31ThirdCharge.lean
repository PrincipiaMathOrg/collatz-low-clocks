import Collatz.Community.Ledger.Row314CofactorCharge
import Collatz.Community.Ledger.Row314Exact62FourReadings

namespace CollatzConjecture.Row314Exact31ThirdCharge

open Row314SmallerTransfers (Meets)
open Row314Exact62FourReadings (four expand_contact contract_contact)

abbrev buyer (t : ℕ) := 4036138705162619529490 + 5750639988671212683264 * t
abbrev lower (t : ℕ) := 433519661603267 + 3^31 * t
abbrev upper (t : ℕ) := 11705030863287872 + 3^34 * t

theorem original_degree (t : ℕ) :
    buyer t = 1062182529298 + 4947802324992 * (815743726 + 3^19*t) := by
  unfold buyer
  ring

/-- The integer at the original buyer degree determines each ternary certificate address. -/
theorem read_address (t r k : ℕ) :
    Row314CofactorCharge.reading 4036138705162619529490 39 21 r 0 k (buyer t) ↔
      ∃ n : ℕ, t = r + 3^k * n := by
  simpa only [buyer, Row314CofactorCharge.stride, pow_zero, one_mul,
    show (2 : ℕ)^39 * 3^21 = 5750639988671212683264 by norm_num] using
    Row314CofactorCharge.decode 4036138705162619529490 39 21 t r 0 k

/-- On either original clock-43 port, the four square-shape readings recover the
contact to the upper or lower neighbour appearing in its chosen priced chart. -/
theorem read_crest (x : ℕ) (a u : ℕ) (odd : u % 2 = 1) (data : x+1 = 2^a * (3*u)) :
    (four (x+1) → Meets x (3*(x+1)-1)) ∧
    (¬four (x+1) → Meets x ((x+1)/3-1)) := by
  have xeq : x = 2^a*(3*u)-1 := by omega
  constructor
  · intro h
    rw [data] at h ⊢
    rw [xeq]
    exact expand_contact a (3*u) (by omega) h
  · intro h
    rw [data] at h ⊢
    rw [show 2^a*(3*u) = (2^a*u)*3 by ring, Nat.mul_div_cancel _ (by decide : 0 < 3), xeq]
    exact contract_contact a u odd h

theorem port_divisibility (t : ℕ) : 3 ∣ lower t + 1 ∧ 3 ∣ upper t + 1 := by
  constructor
  · refine ⟨144506553867756 + 3^30*t, ?_⟩
    unfold lower
    ring
  · refine ⟨3901676954429291 + 3^33*t, ?_⟩
    unfold upper
    ring

private theorem odd_part (v : ℕ) (pos : 0 < v) :
    ∃ a u : ℕ, v = 2^a*u ∧ u%2 = 1 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases e : v%2=0
    · obtain ⟨a,u,h,odd⟩ := ih (v/2) (by omega) (by omega)
      exact ⟨a+1,u,by rw [show 2^(a+1)*u=2*(2^a*u) by rw [pow_succ]; ring,←h]; omega,odd⟩
    · exact ⟨0,v,by simp,by omega⟩

theorem port_contact (x : ℕ) (h : 3 ∣ x+1) :
    (four (x+1) → Meets x (3*(x+1)-1)) ∧
    (¬four (x+1) → Meets x ((x+1)/3-1)) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨a,u,hu,odd⟩ := odd_part v (by omega)
  apply read_crest x a u odd
  rw [hv,hu]
  ring

theorem original_ports (t : ℕ) :
    ∀ x ∈ [lower t, upper t],
      (four (x+1) → Meets x (3*(x+1)-1)) ∧
      (¬four (x+1) → Meets x ((x+1)/3-1)) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact port_contact x (by rw [h]; exact (port_divisibility t).1)
  · simp only [List.mem_singleton] at h
    exact port_contact x (by rw [h]; exact (port_divisibility t).2)

#print axioms original_degree
#print axioms original_ports
#print axioms read_address
#print axioms read_crest
#print axioms port_divisibility
end CollatzConjecture.Row314Exact31ThirdCharge
