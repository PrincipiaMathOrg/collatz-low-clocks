import Collatz.Ledger.PowerTradedRank

/-!
# The extra bit in the 17-cycle

For a second centre -m, a full extra bit can survive only
at m=25. At the new high tier this is excluded by
the binary condition on the actual input.
-/
namespace CollatzConjecture.PowerTradedSeventeen
open PowerSignedEntry (Cycle atTime odds count clock bound)
open PowerSignedLifts (level height)
open PowerSignedBudget (charged)
open PowerTradedPrice (Wide)
set_option maxHeartbeats 6600000
set_option maxRecDepth 60000

variable {m k a H z j r u w : ℕ}

theorem cycle : Cycle 17 11 7 := .inr (.inr ⟨rfl,rfl,rfl⟩)

private theorem checked : ((List.range 73).all fun m =>
    decide (atTime 58 m=atTime 25 m) &&
    (List.range 58).all fun a => decide
      (atTime a m=17 → 7*a=11*odds a m+4 → m=25))=true := by
  decide +kernel

theorem short (s : m≤72) (h : atTime a m=17) (d : 7*a=11*odds a m+4) : m=25 := by
  have f:=List.all_eq_true.mp checked m (List.mem_range.mpr (by omega))
  obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp f
  have turn:=of_decide_eq_true x
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases b : a<58
    · exact of_decide_eq_true (List.all_eq_true.mp y a (List.mem_range.mpr b)) h d
    obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le (show 58≤a by omega)
    have prev : atTime (a-33) m=17 := by
      rw [e,clock,turn] at h
      rw [show a-33=25+j by omega,clock]
      exact h
    have next : odds a m=odds (a-33) m+21 := by
      conv_lhs => rw [show a=a-33+33 by omega,count,prev]
      rw [show odds 33 17=21 by decide +kernel]
    exact ih (a-33) (by omega) prev (by omega)

theorem extra (h : atTime a m=17) (b : a≤H)
    (e : H<level H a 11 7 m 1) : m=25 := by
  have x:=charged cycle h b (by decide : 1≤1)
  have q:=Nat.mul_le_mul_right m (Nat.pow_le_pow_right (show 0<2 by decide)
    (show H+1≤level H a 11 7 m 1 from e))
  rw [pow_succ,mul_assoc] at q
  rw [mul_comm 144] at x
  have sm:=Nat.le_of_mul_le_mul_left (q.trans x) (Nat.two_pow_pos H)
  have k:=bound cycle h
  apply short (by omega) h
  have t:=height cycle h b (by decide : 1≤1)
  unfold level at e t
  have f : a+1=11*((odds a m+1)/7) := by omega
  have v : 7*((odds a m+1)/7)=odds a m+1 := by
    have z : odds a m<7*((odds a m+1)/7) := by omega
    omega
  omega

theorem native (s : Wide u) (k : 4≤H) (e : 3^42*u-5+m=2^H*w)
    (p : 0<u) : m≠5 := by
  rintro rfl
  have l : 5≤3^42*u := le_trans (by decide : 5≤3^42) (Nat.le_mul_of_pos_right _ p)
  rw [Nat.sub_add_cancel l] at e
  have d : 16∣3^42*u := by
    rw [e]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 k) _
  exact s.2 ((show Nat.Coprime 16 (3^42) by decide).dvd_of_dvd_mul_left d)

theorem leftover (h : atTime a m=17) (b : a≤H) (c : z≤1)
    (s : 4≤(odds a m+z)%7) : level H a 11 7 m z+4≤H := by
  have x:=bound cycle h
  unfold level
  omega

#print axioms short
#print axioms extra
#print axioms native
#print axioms leftover
end CollatzConjecture.PowerTradedSeventeen
