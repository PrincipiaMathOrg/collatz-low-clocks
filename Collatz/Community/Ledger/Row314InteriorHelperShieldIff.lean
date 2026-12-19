import Collatz.Community.Ledger.Ray3InheritedShield
import Collatz.Community.Ledger.Row314ExceptionalMenuShieldFree

/-!
Exact Shield status of the interior helper `A q = 48261394+31850496*q` (gate 1 of
`b243_125`) with companion-six buyer `D q = 1696690+1119744*q` (n-f01ea1d4a3).

* `shield_iff`: `Shield (A q) ↔ DirectImages (A q) ∨ CheapSix (D q)` for every `q`.
  The only `CarrySix.Book` gate meeting the line of `A` is `b243_125[1]` under the book form
  of `D`, and no `ConditionalInterior` transition gate meets it.
* `direct_iff`: `DirectImages (A q) ↔ q % 81 = 79 ∧ 160 ≤ q` (only `DirectImages.ray5`).
* `shield_ticket81`: `Shield (A (379+1024*z))` for every `z`, through the `SixDonor` ticket
  `tickets81_24[0]`; in particular Shield is not confined to `q ≡ 7986 mod 8192`
  (`not_only_7986`).
-/

namespace CollatzConjecture.Row314InteriorHelperShieldIff
open ThreeHeightSixGateCertificates
open Row314FootRank (CompanionBook)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Ray3InheritedShield (A D)
open Row314ExceptionalMenuShieldFree (directRays direct_mem miss)
open private shield_of_carry from Collatz.Community.Ledger.SignedCycleSuccessorSix
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

/-- The line of `A`. -/
def lineA : Ray := (48261394, 31850496)

theorem on_lineA (q : ℕ) : In lineA (A q) := by
  show (48261394 + 31850496 * q) % 31850496 = 48261394 % 31850496
  simp [Nat.add_mul_mod_self_left]

def bookA (f : Form) (gs : List Gate) : Bool := gs.all (fun g =>
  disjoint g.form.constant g.form.slope lineA ||
    decide (f = ⟨1696690,1119744⟩ ∧ g.form = ⟨48261394,31850496⟩))

theorem bookA_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) : bookA f gs = true := by
  cases h <;> decide +kernel

theorem registeredA_ok {f : Form} {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => disjoint r.gate.form.constant r.gate.form.slope lineA) = true := by
  cases h <;> decide +kernel

theorem directA_ok : directRays.all (fun p =>
    disjoint p.1 p.2 lineA || decide (p = (5144340754,2579890176))) = true := by
  decide +kernel

/-- Every edge into `A q` comes from `D q`. -/
theorem edge_source {b q : ℕ} (edge : Row314CarrySix.Edge b (A q)) : b = D q := by
  obtain ⟨f,gs,book,g,mg,t,hb,hc⟩ := edge
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.1 (bookA_ok book) g mg) with dis | same
  · exact (miss dis (on_lineA q) hc).elim
  obtain ⟨hf, hg⟩ := of_decide_eq_true same
  subst hf
  rw [hg] at hc
  change 48261394+31850496*q = 48261394+31850496*t at hc
  have ht : t = q := by omega
  subst ht
  exact hb

theorem no_transition (b q : ℕ) : ¬ Row314ConditionalInterior.Transition b (A q) := by
  rintro ⟨_,f,rs,reg,r,mr,t,_,e⟩
  exact miss (List.all_eq_true.1 (registeredA_ok reg) r mr) (on_lineA q) e

theorem gate1_mem : (Row314FootRank.b243_125[1]'(by decide +kernel)) ∈ Row314FootRank.b243_125 :=
  List.getElem_mem _
theorem gate1_form : (Row314FootRank.b243_125[1]'(by decide +kernel)).form = ⟨48261394,31850496⟩ := by
  decide +kernel
theorem ticket81_mem :
    (Row314JointOwnOne.tickets81_24[0]'(by decide +kernel)) ∈ Row314JointOwnOne.tickets81_24 :=
  List.getElem_mem _
theorem ticket81_form :
    (Row314JointOwnOne.tickets81_24[0]'(by decide +kernel)).gate.form = ⟨6124978,4718592⟩ := by
  decide +kernel

theorem shield_of_cheap {q : ℕ} (cheap : CheapSix (D q)) : Shield (A q) :=
  shield_of_carry (j := q) .of243_125 .b243_125 (by decide +kernel) gate1_mem
    (by unfold A; omega) (by rw [gate1_form]; unfold A value; ring) (by unfold D value; ring) cheap

/-- Exact Shield criterion for the interior helper. -/
theorem shield_iff (q : ℕ) : Shield (A q) ↔ Row314RepriceLower.DirectImages (A q) ∨ CheapSix (D q) := by
  constructor
  · intro h
    cases h with
    | seed _ src =>
      rcases src with dir | ⟨b,cheap,edge⟩
      · exact Or.inl dir
      · exact Or.inr (edge_source edge ▸ cheap)
    | next _ step => exact (no_transition _ q step).elim
  · rintro (dir | cheap)
    · exact Row314CarrySixShield.direct dir
    · exact shield_of_cheap cheap

/-- `A q` is a direct image exactly on `q ≡ 79 mod 81`, `q ≥ 160` (ray 5). -/
theorem direct_iff (q : ℕ) : Row314RepriceLower.DirectImages (A q) ↔ q % 81 = 79 ∧ 160 ≤ q := by
  constructor
  · intro h
    obtain ⟨a,s,ms,t,e⟩ := direct_mem h
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.1 directA_ok (a,s) ms) with dis | five
    · exact (miss dis (on_lineA q) e).elim
    · have hp : (a,s) = (5144340754,2579890176) := of_decide_eq_true five
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      change 48261394+31850496*q = 5144340754+2579890176*t at e
      omega
  · rintro ⟨hq, hlo⟩
    have e : A q = 5144340754+2579890176*((q-160)/81) := by
      unfold A
      omega
    rw [e]
    exact .ray5 _

/-- Shield along the `SixDonor` ticket `tickets81_24[0]`: every `q ≡ 379 mod 1024`. -/
theorem shield_ticket81 (z : ℕ) : Shield (A (379+1024*z)) := by
  apply shield_of_cheap
  apply Or.inl
  refine ⟨by unfold D; omega, _, .btickets81_24, _, ticket81_mem, 89+243*z, ?_⟩
  rw [ticket81_form]
  unfold D value
  ring

/-- Shield of `A` is not confined to `q ≡ 7986 mod 8192`. -/
theorem not_only_7986 : Shield (A 379) ∧ 379 % 8192 ≠ 7986 :=
  ⟨by simpa using shield_ticket81 0, by decide⟩

#print axioms shield_iff
#print axioms direct_iff
#print axioms shield_ticket81
end CollatzConjecture.Row314InteriorHelperShieldIff
