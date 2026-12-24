import Collatz.Community.Ledger.OneFamilySingleGateSection

namespace CollatzConjecture.OneFamilySingleGateIssuerOrder
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open OneFamilySingleGateWords
open OneFamilySingleGateSection
set_option maxRecDepth 200000
set_option maxHeartbeats 30000000

private def disjoint (a z : RequestRay × Aff) : Prop :=
  a=z ∨ a.1.parentBase % Nat.gcd a.1.parentStride z.1.parentStride ≠
    z.1.parentBase % Nat.gcd a.1.parentStride z.1.parentStride
private instance (a z : RequestRay × Aff) : Decidable (disjoint a z) := by unfold disjoint; infer_instance

theorem unique_price_chart {a z : RequestRay × Aff} (ha : a∈charts) (hz : z∈charts)
    {t u : ℕ} (eq : parent a.1 t=parent z.1 u) : a=z := by
  have chk : charts.all (fun a => charts.all (fun z => decide (disjoint a z)))=true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chk a ha) z hz) with yes|no
  · exact yes
  · exfalso
    apply no
    have dl := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a.1.parentStride z.1.parentStride)
    have dr := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a.1.parentStride z.1.parentStride)
    have e := congrArg (fun x => x % Nat.gcd a.1.parentStride z.1.parentStride) eq
    simpa only [parent,Nat.add_mod,Nat.mul_mod,dl,dr,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using e

/-- Every actual surviving issuer of this first price is at or above the
least opposite input, including issuers outside the 57 selected rows. -/
theorem issuer_floor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m b : ℕ} (original : Original P m b)
    (r : RequestRay) (reg : r∈paperRequests) (t : ℕ) (hit : parent r t=b)
    (live : drops (source r t) (Nat.size (source r t)) (source r t)=false) :
    m ≤ source r t := by
  obtain ⟨⟨pm,bad,prior⟩,pb,sb,rb,below,fb,high⟩ := original
  by_contra! early
  have bound : 8388608*source r t+7746558 < 243*parent r t := by omega
  obtain ⟨w,hw,eq⟩ := OneFamilySingleGateSection.select reg t bound
  subst r
  have wallet : Allowance P (source w.1 t) := by
    intro c pc sc cheap
    have sh := sparse_profile (fuel:=Nat.size) (rays:=paperRequests) sc
    apply below c pc (by omega)
    rw [show V c=c from rank_at_sparse sc,rb]
    omega
  obtain ⟨ep,small⟩ := contraction_data w hw t
  have pos := prior (source w.1 t) (by omega) early
  have root := prior (value w.2 t) ep (by omega)
  apply fb
  rw [← hit]
  exact (comparison inv w hw t live wallet).mpr (pos.trans root.symm)

/-- At most one above-line registered address can issue a given price. -/
theorem price_address_unique {r q : RequestRay} (hr : r∈paperRequests) (hq : q∈paperRequests)
    (t k : ℕ) (er : 8388608*source r t+7746558 < 243*parent r t)
    (eq : 8388608*source q k+7746558 < 243*parent q k)
    (same : parent r t=parent q k) : r=q ∧ t=k := by
  obtain ⟨a,ha,ra⟩ := OneFamilySingleGateSection.select hr t er
  obtain ⟨z,hz,rz⟩ := OneFamilySingleGateSection.select hq k eq
  subst r
  subst q
  have eqChart := unique_price_chart ha hz same
  subst z
  have pos : 0 < a.1.parentStride := of_decide_eq_true (List.all_eq_true.mp
    (show charts.all (fun w => decide (0 < w.1.parentStride))=true from by decide +kernel) a ha)
  unfold parent at same
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel same)⟩


open private trace contact from Collatz.Community.Ledger.OneFamilySingleGateWords

/-- A whole physical equality line is excluded by a smaller positive ordinary representative. -/
theorem line4416 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) : ¬ leastOpposite P (3695103+4478976*t) := by
  rintro ⟨_,wrong,prior⟩
  have first : trace 11 (3695103,4478976)=some (106539158,129140163) := by decide +kernel
  have second : trace 22 (3460251,4194304)=some (106539158,129140163) := by decide +kernel
  have same := contact inv _ _ _ 11 22 t first second
  change P (3695103+4478976*t) ↔ P (3460251+4194304*t) at same
  exact wrong (same.trans (prior _ (by omega) (by omega)))

end CollatzConjecture.OneFamilySingleGateIssuerOrder
#print axioms CollatzConjecture.OneFamilySingleGateIssuerOrder.unique_price_chart
#print axioms CollatzConjecture.OneFamilySingleGateIssuerOrder.issuer_floor
#print axioms CollatzConjecture.OneFamilySingleGateIssuerOrder.price_address_unique
#print axioms CollatzConjecture.OneFamilySingleGateIssuerOrder.line4416
