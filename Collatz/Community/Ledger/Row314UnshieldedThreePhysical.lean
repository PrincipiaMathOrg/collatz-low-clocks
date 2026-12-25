import Collatz.Community.Ledger.Row314UnshieldedThreeRebase
import Collatz.Community.Ledger.Row314UnshieldedThreeFee0
import Collatz.Community.Ledger.Row314UnshieldedThreeFee1
import Collatz.Community.Ledger.Row314UnshieldedThreeFee2
import Collatz.Community.Ledger.Row314UnshieldedThreeFee3
import Collatz.Community.Ledger.Row314UnshieldedThreeFee4
import Collatz.Community.Ledger.Row314UnshieldedThreeFee5
import Collatz.Community.Ledger.Row314UnshieldedThreeFee6
import Collatz.Community.Ledger.Row314UnshieldedThreeFee7
import Collatz.Community.Ledger.Row314UnshieldedThreeFee8
import Collatz.Community.Ledger.Row314UnshieldedThreeFee9
import Collatz.Community.Ledger.Row314UnshieldedThreeFee10
import Collatz.Community.Ledger.Row314UnshieldedThreeFee11
namespace CollatzConjecture.Row314UnshieldedThree
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000
theorem source_safe {g : Form} (h : g∈sources) (j : ℕ) :
    Row314ShieldOriginalLookup.cheapSix (value g j)≠true := by
  apply cheap_miss _ _ j
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Row314UnshieldedThreeFee0.paid
  · exact Row314UnshieldedThreeFee1.paid
  · exact Row314UnshieldedThreeFee2.paid
  · exact Row314UnshieldedThreeFee3.paid
  · exact Row314UnshieldedThreeFee4.paid
  · exact Row314UnshieldedThreeFee5.paid
  · exact Row314UnshieldedThreeFee6.paid
  · exact Row314UnshieldedThreeFee7.paid
  · exact Row314UnshieldedThreeFee8.paid
  · exact Row314UnshieldedThreeFee9.paid
  · exact Row314UnshieldedThreeFee10.paid
  · exact Row314UnshieldedThreeFee11.paid


theorem edge_census : jointTest=true := by decide +kernel

theorem outside {f : Form} (hf : f∈requests) (j : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield (value f j) := by
  intro h
  have hit := (Row314ShieldOriginalLookup.check_iff _).mpr h
  obtain start|one := Bool.or_eq_true_iff.mp hit
  · obtain dir|edge := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp start).2
    · exact direct_miss hf j dir
    · obtain ⟨_,low,s,gs,book,g,gm,t,rfl,eqn⟩ := (Row314ShieldOriginalLookup.incoming_iff _ _).mp edge
      have got := joint_mem edge_census book gm hf t j eqn.symm
      obtain ⟨p,mp,k,alg⟩ := rebase got hf t j eqn.symm
      rw [alg] at low
      exact source_safe mp k low
  · exact no_transition hf j _ ((Row314TransitionDecision.check_iff _ _).mp (Bool.and_eq_true_iff.mp one).1)

#print axioms source_safe
#print axioms outside

end CollatzConjecture.Row314UnshieldedThree
