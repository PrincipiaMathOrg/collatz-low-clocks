import Collatz.Community.Ledger.MixedVisitRefinement

/-! Short explicit first contacts and two disjoint choices above every
odd binary address. The caller may use the 1024-point window anywhere. -/
namespace CollatzConjecture.MixedShortContacts
open Function OddForkConstruction
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem lift {n r p m j : ℕ} (ho : n%2=1) (hr : n%p=r)
    (hp : 0 < m) (hlt : m < r) (hs : 2^j ≤ p)
    (ht : shortcutStep^[j] m=3*r+1) (hc : shortcutSlope j m=3*p) :
    Contact n 1 (j+1) := by
  have hn : r+p*(n/p)=n := by rw [←hr,Nat.mod_add_div]
  let z := m+2^j*(n/p)
  have he : shortcutStep^[j] z=2*shortcutStep^[1] n := by
    unfold z
    rw [shortcutIterate_add_pow,ht,hc,iterate_one,shortcutStep_of_mod_two_eq_one ho]
    rw [mul_assoc 3 p]
    omega
  refine ⟨z,by unfold z; omega,?_,he,?_⟩
  · unfold z
    have := Nat.mul_le_mul_right (n/p) hs
    omega
  · rw [iterate_succ_apply',he]
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega

theorem at273 {n : ℕ} (ho : n%2=1) (hr : n%729=273) :
    Contact n 1 10 :=
  lift (m:=191) (j:=9) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at30 {n : ℕ} (ho : n%2=1) (hr : n%2187=30) :
    Contact n 1 12 :=
  lift (m:=27) (j:=11) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at111 {n : ℕ} (ho : n%2=1) (hr : n%2187=111) :
    Contact n 1 12 :=
  lift (m:=103) (j:=11) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at444 {n : ℕ} (ho : n%2=1) (hr : n%2187=444) :
    Contact n 1 12 :=
  lift (m:=415) (j:=11) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at1623 {n : ℕ} (ho : n%2=1) (hr : n%2187=1623) :
    Contact n 1 12 :=
  lift (m:=1519) (j:=11) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at1845 {n : ℕ} (ho : n%2=1) (hr : n%2187=1845) :
    Contact n 1 12 :=
  lift (m:=1727) (j:=11) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

theorem at11994 {n : ℕ} (ho : n%2=1) (hr : n%19683=11994) :
    Contact n 1 15 :=
  lift (m:=9983) (j:=14) ho hr (by decide) (by decide) (by decide) (by decide) (by decide)

def Second (n : ℕ) : Prop := n%2187=30 ∨ n%2187=111 ∨ n%2187=1623

theorem second_contact {n : ℕ} (ho : n%2=1) (hs : Second n) : Contact n 1 12 := by
  rcases hs with h|h|h
  · exact at30 ho h
  · exact at111 ho h
  · exact at1623 ho h

theorem first_window (b : ℕ) :
    ∃ u : ℕ, u<1024 ∧ (b+2^61*u)%729=273 := by
  refine ⟨(285+729-212*b%729)%729,by omega,?_⟩
  omega

theorem second_window (b : ℕ) :
    ∃ u : ℕ, u<1024 ∧ Second (b+2^61*u) := by
  let a := (212*b)%2187
  have ha : a<2187 := Nat.mod_lt _ (by decide)
  unfold Second
  by_cases h : a≤717
  · exact ⟨717-a,by omega,Or.inr (Or.inr (by unfold a; omega))⟩
  by_cases h' : a≤1662
  · exact ⟨1662-a,by omega,Or.inr (Or.inl (by unfold a at *; omega))⟩
  by_cases h'' : a≤1986
  · exact ⟨1986-a,by omega,Or.inl (by unfold a at *; omega)⟩
  exact ⟨2187+717-a,by omega,Or.inr (Or.inr (by unfold a at *; omega))⟩

#print axioms first_window
#print axioms second_window
#print axioms lift
end CollatzConjecture.MixedShortContacts
