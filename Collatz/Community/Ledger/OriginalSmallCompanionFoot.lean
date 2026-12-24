import Collatz.Community.Ledger.Row314FootData
namespace CollatzConjecture.OriginalSmallCompanionFoot
open ThreeHeightSixGateCertificates (Gate)
open Row314FootRank (CompanionBook Foot)
def target (t : ℕ) := 65170+147456*t
def safe (g : Gate) := if target 17<g.form.constant%g.form.slope then true else
  (List.range 18).all fun t=>decide (target t%g.form.slope ≠g.form.constant%g.form.slope)

theorem avoids {g : Gate} (ok : safe g=true) {t : ℕ} (small : t<18) :
    target t%g.form.slope≠g.form.constant%g.form.slope :=by
  unfold safe at ok
  split at ok
  · have top : target t≤target 17 :=by unfold target;omega
    have h:=(Nat.mod_le (target t) g.form.slope).trans top
    omega
  · exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range.mpr small))

set_option maxRecDepth 60000
set_option maxHeartbeats 85000000

theorem numerical {gs : List Gate} (registered : CompanionBook gs) : gs.all safe=true := by
  cases registered <;> decide +kernel

theorem none {t : ℕ} (small : t<18) : ¬Foot (target t) :=by
  rintro ⟨gs,registered,g,mem,h⟩
  exact avoids (List.all_eq_true.mp (numerical registered) g mem) small h
#print axioms numerical
#print axioms none
end CollatzConjecture.OriginalSmallCompanionFoot
