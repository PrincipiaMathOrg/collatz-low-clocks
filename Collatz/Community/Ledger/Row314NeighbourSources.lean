import Collatz.Community.Ledger.Row314NeighbourShield
import Collatz.Community.Ledger.Row314NeighbourTickets

/- Compression at the actual buyer. The chart is 3 times wider than the
   progression of surviving buyers. Both other lifts have no Source. -/
namespace CollatzConjecture.Row314NeighbourSources

open Row314NeighbourShield (gate header nb caller gate_iff source_request)
open Row314NeighbourTickets (contact BinaryHit cheap_iff starts_after)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def Slice (b : ℕ) := b % 2348273369088 = 1192762830610
def axis (z : ℕ) := 5889309568786 + 7044820107264*z
def Live (z : ℕ) := (∃ t, z=3+3*t) ∨ z%27=11 ∨ BinaryHit z

theorem chart {b : ℕ} (here : Slice b) : b % 18345885696 = 280260370 := by
  unfold Slice at here
  rw [← Nat.mod_mod_of_dvd b (by decide : 18345885696 ∣ 2348273369088),here]

theorem on_axis (z : ℕ) : Slice (axis z) := by
  have eq : axis z = 1192762830610 + 2348273369088*(2+3*z) := by unfold axis; ring
  unfold Slice
  rw [eq,Nat.add_mul_mod_self_left]

theorem gate_address (z : ℕ) : axis z = gate (52+64*z) := by unfold axis gate; ring
theorem ticket_address (z : ℕ) : header (52+64*z) = contact z := by unfold header contact; ring

theorem address (e n : ℕ) : nb e n = axis (3+e+3*n) := by unfold nb axis; ring

theorem index {u : ℕ} (here : Slice (gate u)) : ∃ z, u = 52+64*z := by
  have h : Nat.ModEq 2348273369088 (165393231634+110075314176*u)
      (165393231634+110075314176*52) := here
  have eq : u % 64 = 52 :=
    (h.add_left_cancel' 165393231634).cancel_left_div_gcd (by decide)
  exact ⟨u/64,by simpa only [eq] using (Nat.mod_add_div u 64).symm⟩

theorem axis_iff (z : ℕ) : Shield (axis z) ↔ Live z := by
  rw [gate_address,gate_iff,ticket_address]
  exact cheap_iff z

theorem live_lower {z : ℕ} (live : Live z) : 3 ≤ z :=
  starts_after ((cheap_iff z).mpr live)

/-- Completeness in both directions uses actual natural indices for each ticket. -/
theorem slice_iff {b : ℕ} (here : Slice b) :
    Shield b ↔ ∃ z, b = axis z ∧ Live z := by
  constructor
  · intro sh
    obtain ⟨u,rfl,c⟩ := (Row314NeighbourShield.large_iff
      (Row314NeighbourShield.widen (chart here))).mp sh
    obtain ⟨z,rfl⟩ := index here
    exact ⟨z,(gate_address z).symm,(cheap_iff z).mp (ticket_address z ▸ c)⟩
  · rintro ⟨z,rfl,live⟩
    exact (axis_iff z).mpr live

theorem source_axis {h : ℕ} (src : Source h) (here : Slice (parent h)) :
    ∃ z, parent h = axis z ∧ Live z := by
  apply (slice_iff here).mp
  exact Classical.byContradiction fun ns => Ray40ChartClassSource.not_source (chart here) ns src

/-- Includes the three small points and the two other lifts of the slice. -/
theorem source_bounds {h : ℕ} (src : Source h) (here : Slice (parent h)) :
    parent h % 7044820107264 = 5889309568786 ∧ 27023769890578 ≤ parent h := by
  obtain ⟨z,eq,live⟩ := source_axis src here
  have lo := live_lower live
  rw [eq]
  unfold axis
  exact ⟨by rw [Nat.add_mul_mod_self_left],by omega⟩

theorem excluded_lifts {h : ℕ}
    (off : parent h % 7044820107264 = 1192762830610 ∨
           parent h % 7044820107264 = 3541036199698) : ¬Source h := by
  intro src
  have here : Slice (parent h) := by
    unfold Slice
    rw [← Nat.mod_mod_of_dvd (parent h) (by decide : 2348273369088 ∣ 7044820107264)]
    rcases off with l|r
    · rw [l]
    · rw [r]
  have := (source_bounds src here).1
  omega

theorem excluded_start {h z : ℕ} (eq : parent h = axis z) (lo : z < 3) : ¬Source h := by
  intro src
  have here : Slice (parent h) := eq.symm ▸ on_axis z
  have := (source_bounds src here).2
  unfold axis at eq
  omega

theorem first_iff (n : ℕ) : Shield (nb 1 n) ↔ BinaryHit (4+3*n) := by
  rw [address,axis_iff]
  change Live (4+3*n) ↔ _
  constructor
  · rintro (⟨t,eq⟩|eq|hit)
    · omega
    · omega
    exact hit
  exact fun hit => Or.inr (Or.inr hit)

theorem second_iff (n : ℕ) : Shield (nb 2 n) ↔ n%9=2 ∨ BinaryHit (5+3*n) := by
  rw [address,axis_iff]
  change Live (5+3*n) ↔ _
  constructor
  · rintro (⟨t,eq⟩|eq|hit)
    · omega
    · exact Or.inl (by omega)
    exact Or.inr hit
  · rintro (eq|hit)
    · exact Or.inr (Or.inl (by omega))
    exact Or.inr (Or.inr hit)

theorem first_caller (n : ℕ) : CheapSix (caller 1 n) ↔ BinaryHit (4+3*n) :=
  (Row314NeighbourShield.shield_iff 1 n).symm.trans (first_iff n)

theorem second_caller (n : ℕ) :
    CheapSix (caller 2 n) ↔ n%9=2 ∨ BinaryHit (5+3*n) :=
  (Row314NeighbourShield.shield_iff 2 n).symm.trans (second_iff n)

theorem source_first {h n : ℕ} (src : Source h) (eq : parent h = nb 1 n) :
    BinaryHit (4+3*n) :=
  (first_caller n).mp (Row314NeighbourShield.source_caller src eq)

theorem source_second {h n : ℕ} (src : Source h) (eq : parent h = nb 2 n) :
    n%9=2 ∨ BinaryHit (5+3*n) :=
  (second_caller n).mp (Row314NeighbourShield.source_caller src eq)

#print axioms chart
#print axioms on_axis
#print axioms gate_address
#print axioms ticket_address
#print axioms address
#print axioms index
#print axioms axis_iff
#print axioms live_lower
#print axioms slice_iff
#print axioms source_axis
#print axioms source_bounds
#print axioms excluded_lifts
#print axioms excluded_start
#print axioms first_iff
#print axioms second_iff
#print axioms first_caller
#print axioms second_caller
#print axioms source_first
#print axioms source_second
end CollatzConjecture.Row314NeighbourSources
