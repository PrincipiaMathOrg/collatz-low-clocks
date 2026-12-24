import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.Row314SourceReturnWallet
open Row314DirectAffineCoupons (cut val valid grant)
open Row314RegisteredCarryCharts (source buyer)
open Row314Raw53Original6696 (Guard signedBuyer)
open HeightOneJacobiChargeSeries (observed atCharge)
set_option exponentiation.threshold 4096

theorem guard_ext {a b : Guard} (row : a.nativeRow=b.nativeRow) (start : a.first=b.first)
    (step : a.stride=b.stride) (offset : a.offset=b.offset) : a=b := by
  cases a
  cases b
  simp_all

structure Offer where
  guard : Guard
  nativeStart : ℕ
  nativeStep : ℕ
  first : ℕ
  bits : ℕ
  priceStart : ℕ
  priceStep : ℕ
  clock : ℕ
  crossed : Bool

def donor (c : Offer) := cut (454445362,603979776) c.priceStart c.priceStep

def check (c : Offer) := decide (c.guard.nativeRow.2.1+c.guard.nativeRow.2.2*c.nativeStart=c.first ∧
    c.guard.nativeRow.2.2*c.nativeStep=2^c.bits) &&
  valid (cut source c.first (2^c.bits)) (donor c) c.clock 0 1 c.crossed

theorem raw_original (c : Offer) (ok : check c = true) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (c.first+2^c.bits*k))) :
    ThreeLowPairRank.Q P (buyer (c.first+2^c.bits*k)) := by
  have verified := (Bool.and_eq_true_iff.mp ok).2
  have wallet (j : ℕ) : Row314DirectAffineCoupons.stock (val (donor c) j) ≤ 1*val (donor c) j := by
    rw [Nat.one_mul,donor,Row314DirectAffineCoupons.val_cut]
    exact (Row314Shared54Coupons.wallet0 _).le
  have paid := grant wallet verified k
  rw [Row314DirectAffineCoupons.val_cut] at paid
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(c.first+2^c.bits*k)) _ inv prior
  intro h v addr param
  have ev : v=c.first+2^c.bits*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) paid

theorem signed_original (c : Offer) (mem : c.guard ∈ Row314Raw53Original6696.guards)
    (ok : check c = true) (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer c.guard (c.nativeStart+c.nativeStep*k))) :
    ThreeLowPairRank.Q P (signedBuyer c.guard (c.nativeStart+c.nativeStep*k)) := by
  obtain ⟨a,m⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have raw : Row314Raw53NativePhases.raw c.guard.nativeRow (c.nativeStart+c.nativeStep*k) = c.first+2^c.bits*k := by
    change c.guard.nativeRow.2.1+c.guard.nativeRow.2.2*(c.nativeStart+c.nativeStep*k)=_
    rw [Nat.mul_add,← Nat.add_assoc,a,← Nat.mul_assoc,m]
  rw [Row314Raw53Original6696.same_buyer c.guard mem,raw] at prior ⊢
  exact raw_original c ok k inv prior

def Reading (c : Offer) (B : ℕ) : Prop :=
  observed (PowerSeries.coeff B (atCharge (buyer c.first))) (2^(20+c.bits)*3^21)

theorem reading_iff (c : Offer) (B : ℕ) : Reading c B ↔ ∃ k, B=buyer (c.first+2^c.bits*k) := by
  rw [Reading,HeightOneJacobiChargeSeries.observed_iff,HeightOneBuyerCoefficient.selected_iff]
  have value (k : ℕ) : buyer (c.first+2^c.bits*k) = buyer c.first+(2^(20+c.bits)*3^21)*k := by
    unfold buyer
    rw [pow_add]
    ring
  simp only [value]

theorem observed_original (c : Offer) (ok : check c = true) {B : ℕ} (hit : Reading c B)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P B) :
    ThreeLowPairRank.Q P B := by
  obtain ⟨k,rfl⟩ := (reading_iff c B).mp hit
  exact raw_original c ok k inv prior

#print axioms raw_original
#print axioms signed_original
#print axioms reading_iff
#print axioms observed_original
end CollatzConjecture.Row314SourceReturnWallet
