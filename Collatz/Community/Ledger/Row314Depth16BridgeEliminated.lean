import Collatz.Community.Ledger.Row314WiderBridgeNoMark
import Collatz.Community.Ledger.Row314Depth14ShieldWitnesses
import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.Row314Depth16BridgeEliminated

open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Ray40Expanded (caller)
open Row314Ray40ThreeGates (Funded Remaining)
open Row314Depth14Shield (B shieldRays)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314PrepaidFrontier (old)
open Row314BatchRetainedShield (stock)
open Row314CostedPointed (K)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

theorem address_at_depth14 (t : ℕ) : parent (2^14*t)=B t := by
  show 82+288*(2^14*t) = 82+4718592*t
  ring

theorem no_mark_at_depth14 (t : ℕ) : ¬Thin43Transport.Mark (parent (2^14*t)) := by
  rw [address_at_depth14]
  exact Row314WiderBridgeNoMark.no_mark_on_depth14_bridge t

theorem source_at_depth14 {t : ℕ} (source : Source (2^14*t)) :
    Shield (B t) ∧ old (B t)=K*(2^30*B t) := by
  have priced := Thin43Transport.source_price source (no_mark_at_depth14 t)
  rw [address_at_depth14] at priced
  exact ⟨priced.1,priced.2.2⟩

theorem no_source_at_depth16 (t : ℕ) : ¬Source (2^16*t) := by
  intro source
  have at14 : Source (2^14*(4*t)) := by
    rw [show (2:ℕ)^14*(4*t)=2^16*t by ring]
    exact source
  exact Row314Depth14Shield.no_shield_at_depth16 t (source_at_depth14 at14).1

theorem source_at_depth15 {t : ℕ} (source : Source (2^15*t)) :
    ∃ v, t=13432850137+19591041024*v := by
  have at14 : Source (2^14*(2*t)) := by
    rw [show (2:ℕ)^14*(2*t)=2^15*t by ring]
    exact source
  exact (Row314Depth14Shield.shield_at_depth15_iff t).mp (source_at_depth14 at14).1

theorem exact_price_of_shield_ray {r : ℕ × ℕ} (mem : r∈shieldRays) (v : ℕ) :
    old (B (r.1+r.2*v))=K*(2^30*B (r.1+r.2*v)) := by
  classical
  let t := r.1+r.2*v
  have on : Shield (B t) := (Row314Depth14Shield.shield_iff_six_rays t).mpr ⟨r,mem,v,rfl⟩
  have row : B t % 576 = 82 := by
    simp only [B,show (4718592:ℕ)=576*8192 by decide,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  have rate : stock (B t) = 2^30*B t := shield_stock row on
  have unmarked : ¬Thin43Transport.Mark (B t) := by
    rw [←address_at_depth14]
    exact no_mark_at_depth14 t
  exact (Row314CostlyTerminalLift.at_retained unmarked).trans (congrArg (K*·) rate)

/-- The remaining callback needs no index divisible by 2^14 outside the six
  Shield progressions. All its other hypotheses and its rank remain literal. -/
def Eligible (h : ℕ) : Prop :=
  ¬(2:ℕ)^14∣h ∨ ∃ r∈shieldRays, ∃ v, h=2^14*(r.1+r.2*v)

theorem eligible_of_source {h : ℕ} (source : Source h) : Eligible h := by
  by_cases div : (2:ℕ)^14∣h
  · rcases div with ⟨t,rfl⟩
    obtain ⟨r,mem,v,rfl⟩ := Row314Depth14Shield.shield_in_six_rays (source_at_depth14 source).1
    exact Or.inr ⟨r,mem,v,rfl⟩
  · exact Or.inl div

def WidenedRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Eligible h → Source h → ¬Purchased (parent h) →
    (∀ s, parent h=value caller s → ¬Funded s) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff_widened {P : ℕ → Prop} : Remaining P ↔ WidenedRemaining P := by
  exact ⟨fun all h _ => all h, fun all h source => all h (eligible_of_source source) source⟩

theorem open_steps_iff_widened :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ WidenedRemaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans remaining_iff_widened

#print axioms no_source_at_depth16
#print axioms source_at_depth15
#print axioms exact_price_of_shield_ray
#print axioms open_steps_iff_widened
end CollatzConjecture.Row314Depth16BridgeEliminated
