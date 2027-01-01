import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Book112Selected
import Collatz.Community.Ledger.Book112Fees
namespace CollatzConjecture.Book112Joint
open Book112Clocks Book112Fees
open Function KeptPairTile KeptPairLanguage
open Row314ShieldFloor (Kept' joint Explicit')
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314CommonRank (Paid)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

theorem kept (j : ℕ) : Kept' (C j) ∧ Kept' (A j) := by
  obtain ⟨fc,fa,ec,ea⟩:=tickets j
  have early : Row314ChooseSix.Earlier CheapSix (B j) := .inr (Book112Selected.buyer j)
  constructor
  · exact ⟨Row314JointPrice.keep_of_foot fc,
      fun p => p.2.2.2.2 (.inl ⟨B j,early,ec⟩)⟩
  · exact ⟨Row314JointPrice.keep_of_foot fa,
      fun p => p.2.2.2.2 (.inl ⟨B j,early,ea⟩)⟩

theorem explicit (j : ℕ) : Explicit' (h j) := by
  have tag : h j=7+8*(107771+73728*j) := by unfold h;omega
  refine ⟨.inr ⟨by omega,?_⟩,?_⟩
  · change Kept' (Row314CommonRank.parent (h j))
    rw [address];exact (kept j).1
  rw [tag]
  exact named_off (by omega)

theorem price (j L : ℕ) :
    joint L (C j)=2^65*C j ∧ joint L (A j)≤2^65*A j := by
  obtain ⟨lc,la⟩:=live j
  obtain ⟨fc,fa⟩:=fees CheapSix Shield Donors j
  unfold joint Row314ShieldFloor.weight' Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 lc (by unfold C; omega),
    ThreeRow314Price.at_open314 la (by unfold A; omega),
    Row314ShieldFloor.off (kept j).1.2,Row314ShieldFloor.off (kept j).2.2]
  exact ⟨congrArg (fun n => n*C j) fc,Nat.mul_le_mul_right _ fa⟩

theorem affordable (j L : ℕ) : joint L (A j)<joint L (C j) := by
  obtain ⟨ec,ea⟩:=price j L
  rw [ec]
  exact ea.trans_lt (Nat.mul_lt_mul_of_pos_left (by unfold A C;omega) (by decide))

theorem new_payment {u d : ℕ} (go : MeetsAt u d) (L : ℕ) :
    Explicit' (h (J u)) ∧ Paid (joint L) (h (J u)) ∧
    shortcutStep^[28] (9*C (J u)-1) ≠ shortcutStep^[29] (9*A (J u)-1) :=
  ⟨explicit _,purchase (affordable _ _) go,disjoint u⟩

theorem first (z L : ℕ) :
    let j:=808+1024*z
    Explicit' (h j) ∧ Paid (joint L) (h j) ∧
    shortcutStep^[28] (9*C j-1) ≠ shortcutStep^[29] (9*A j-1) := by
  dsimp only
  rw [show 808+1024*z=J (3+4*z) by unfold J;omega]
  exact new_payment (short z) L

theorem arbitrary (k : ℕ) {e w f} (ok : Word e w f) :
    let d:=k+bits (e::(w++[f]))
    ∃ r, r<2^d ∧ ∀ z L,
      let u:=r+2^d*z
      Explicit' (h (J u)) ∧ Paid (joint L) (h (J u)) ∧
      shortcutStep^[28] (9*C (J u)-1) ≠ shortcutStep^[29] (9*A (J u)-1) ∧
      MeetsAt u d ∧ ∀ i, i<d → ¬MeetsAt u i := by
  obtain ⟨r,lt,hits⟩:=words k ok
  refine ⟨r,lt,?_⟩
  intro z L
  obtain ⟨e,p,n⟩:=new_payment (hits z).1 L
  exact ⟨e,p,n,hits z⟩

theorem late (k : ℕ) :
    ∃ r, r<2^(k+16) ∧ ∀ z L,
      let u:=r+2^(k+16)*z
      Explicit' (h (J u)) ∧ Paid (joint L) (h (J u)) ∧
      shortcutStep^[28] (9*C (J u)-1) ≠ shortcutStep^[29] (9*A (J u)-1) ∧
      MeetsAt u (k+16) ∧ ∀ i, i<k+16 → ¬MeetsAt u i := by
  have ok : Word ⟨2296,13,205,729⟩ [] ⟨4,3,2,3⟩ :=
    ⟨List.mem_cons_self,by simp,List.mem_cons_self⟩
  exact arbitrary k ok

#print axioms explicit
#print axioms price
#print axioms first
#print axioms arbitrary
#print axioms late
end CollatzConjecture.Book112Joint
