import Collatz.Community.Ledger.WalletFirstPair
import Collatz.Community.Ledger.WalletFirstCut
import Collatz.Community.Ledger.WalletChartFullOriginal
/-! Exact reduction of parallel, strictly funded raw purchases to a
retained menu, and transfer to the original licensed rank. -/

namespace CollatzConjecture.WalletLicensedMenu
open WalletNaturalFare (charts charge Chart Row Row.side stock upper translate)
open WalletFirstPair (Uses Keep Ticket slots ceiling)
open WalletReceiptPruning (book Pays)
open WalletCriticalSampleCheck (axis S)
open WalletLadderWords (C)
open WalletChartNaturalPrice (W D Match)
open WalletChartAllMembers (Funded)
open WalletChartSurplus (Strict)
open WalletChartSlopeEquality (power)
local notation "Phys" => WalletCriticalSampleCheck.Row
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

variable {z : Phys} {R g j h k n : ℕ} {b : Bool} {x : Ticket}

/-- Both tests mention the canonical key. Neither requires a search for its
lift at the query buyer. Support membership is checked separately. -/
def Tests (z : Phys) (R g : ℕ) (x : Ticket) : Prop :=
  (2:ℝ)^g * charge (book z) x < 1 ∧ 2^g*C x.2.r < W*axis z R

def Parallel (z : Phys) (b : Bool) (h k : ℕ) : Prop :=
  power z b+25+k = power z (!b)+19+h

def Physical (z : Phys) (R g : ℕ) : Prop :=
  ∃ b j h k, ∃ n : ℕ, Match z b R j h k (n:ℤ) ∧ Parallel z b h k ∧
    Funded z b j h k g ∧ 2^g*C n < W*axis z R

theorem port (z : Phys) (b : Bool) (R : ℕ) :
    ((book z).side b).port R = (WalletChartNaturalPorts.owner z b R:ℤ)+1 := by
  rw [WalletReceiptPruning.target_eq,WalletReceiptPruning.endpoint]
  push_cast
  rfl

theorem flip (z : Phys) (b : Bool) :
    ((book z).side b).swap = (book z).side (!b) := by cases b <;> rfl

theorem order (z : Phys) (b : Bool) :
    ((book z).side b).p = power z b ∧ ((book z).side b).q = power z (!b) := by
  cases z <;> cases b <;> decide

theorem fee_iff :
    (2:ℝ)^g * charge (book z) x < 1 ↔ Strict z x.1 false x.2.j x.2.h g := by
  have sides : ((book z).side x.1).stride = S z := by cases z <;> cases x.1 <;> rfl
  have slopeEq : WalletChartNaturalPorts.slope z x.1 = 3^((book z).side x.1).p := by
    rw [(order z x.1).1,WalletChartSlopeEquality.slope_pow]
  have sz : 0 < S z := by cases z <;> decide
  change (2:ℝ)^g * charge (book z) x < 1 ↔
    2^g*D*WalletChartNaturalPorts.slope z x.1*2^x.2.j < W*S z*3^19*3^x.2.h
  rw [slopeEq]
  unfold charge WalletNaturalFare.fee Row.scale D W
  rw [sides]
  constructor
  · intro fit
    field_simp at fit
    suffices (2:ℝ)^g*61917364224*3^((book z).side x.1).p*2^x.2.j <
        2^30 * (S z:ℝ)*3^19*3^x.2.h by exact_mod_cast this
    linarith
  intro fit
  have realFit : (2:ℝ)^g*61917364224*3^((book z).side x.1).p*2^x.2.j <
      2^30 * (S z:ℝ)*3^19*3^x.2.h := by exact_mod_cast fit
  field_simp
  linarith only [realFit]

theorem issued (e : Uses (book z) R (n:ℤ) x)
    (fit : (2:ℝ)^g * charge (book z) x < 1) :
    ∃ k, Match z x.1 R x.2.j x.2.h k (n:ℤ) ∧ Parallel z x.1 x.2.h k ∧
      Funded z x.1 x.2.j x.2.h k g := by
  obtain ⟨_,_,lo,k,hi,p⟩ := e
  rw [port] at lo
  rw [flip,port] at hi
  rw [(order z x.1).1,(order z x.1).2] at p
  have par : Parallel z x.1 x.2.h k := by unfold Parallel; omega
  exact ⟨k,⟨lo,hi⟩,par,WalletFirstCut.second_test par (fee_iff.mp fit)⟩

theorem witness (c : x ∈ charts (book z) R) (t : Tests z R g x) :
    ∃ (n k : ℕ), Uses (book z) R (n:ℤ) x ∧ Match z x.1 R x.2.j x.2.h k (n:ℤ) ∧
      Parallel z x.1 x.2.h k ∧ Funded z x.1 x.2.j x.2.h k g ∧ 2^g*C n < W*axis z R := by
  have pay := (WalletReceiptPruning.residue_test c t.1).mpr t.2
  obtain ⟨_,n,e,cash⟩ := pay
  obtain ⟨k,m,p,f⟩ := issued e t.1
  exact ⟨n,k,e,m,p,f,cash⟩

/-- Recover the entire parity cell and its common lift from finite
parallel paths. Both translates use the same Euclidean quotient. -/
theorem recover (p : Match z b R j h k (n:ℤ)) (par : Parallel z b h k) :
    Uses (book z) R (n:ℤ) (b,⟨j,h,n%2^j⟩) := by
  let A := (book z).side b
  let r := n%2^j
  let w : ℤ := n/((2:ℕ)^j)
  have eq : (n:ℤ) = r + 2^j*w := by
    change (n:ℤ) = (r:ℤ) + 2^j*(((n/2^j:ℕ)):ℤ)
    exact_mod_cast (Nat.mod_add_div n (2^j)).symm
  have lo : WalletPositiveFareFloor.Path j h (stock n) (A.port R) := by
    dsimp only [A]
    rw [port]
    exact p.1
  have hi : WalletPositiveFareFloor.Path j k (upper n) (A.swap.port R) := by
    dsimp only [A]
    rw [flip,port]
    exact p.2
  have parallelEq : 19+h+A.q = 25+k+A.p := by
    dsimp only [A]
    rw [(order z b).1,(order z b).2]
    unfold Parallel at par
    omega
  have back₁ := translate lo (-(3^19*w))
  have back₂ := translate hi (-(3^25*w))
  have low : stock n + 2^j * -(3^19*w) = stock r := by
    unfold stock
    linear_combination 3^19*eq
  have high : upper n + 2^j * -(3^25*w) = upper r := by
    unfold upper
    linear_combination 3^25*eq
  rw [low] at back₁
  rw [high] at back₂
  refine ⟨?_,⟨w,eq⟩,lo,k,hi,parallelEq⟩
  change Chart A R ⟨j,h,r⟩
  refine ⟨Nat.mod_lt _ (by positivity), k,_,_,w,back₁,back₂,parallelEq,?_,?_⟩
  · dsimp only; rw [pow_add]; ring
  rw [pow_add]; ring

theorem physical_iff :
    Physical z R g ↔ ∃ x, Pays z R g x := by
  constructor
  · rintro ⟨b,j,h,k,n,p,par,f,cash⟩
    exact ⟨(b,⟨j,h,n%2^j⟩),fee_iff.mpr f.1,n,recover p par,cash⟩
  rintro ⟨x,fit,n,e,cash⟩
  obtain ⟨k,p,par,f⟩ := issued e fit
  exact ⟨x.1,x.2.j,x.2.h,k,n,p,par,f,cash⟩

/-- The finite test is exact for the parallel, strictly funded, raw
claim. It does not attempt to detect unrelated discounted receipts. -/
theorem menu (z : Phys) (R : ℕ) :
    ∃ M : Finset Ticket, M.card ≤ slots (ceiling (book z) R 1) ∧
      (∀ x ∈ M, x ∈ charts (book z) R ∧ Keep (book z) x) ∧
      ∀ g, Physical z R g ↔ ∃ x ∈ M, Tests z R g x := by
  obtain ⟨M,sz,live,both⟩ := WalletReceiptPruning.all_savings z R
  exact ⟨M,sz,live,fun g => physical_iff.trans (both g)⟩

#print axioms witness
#print axioms recover
#print axioms physical_iff
#print axioms menu

/-- A fully integral capacity, with both strict inequalities rounded
in the safe direction. The sticker denominator uses only the residue. -/
def capacity (z : Phys) (R : ℕ) (x : Ticket) : ℕ :=
  min ((W*S z*3^19*3^x.2.h - 1) /
    (D*WalletChartNaturalPorts.slope z x.1*2^x.2.j))
    ((W*axis z R - 1) / C x.2.r)

private theorem strict_div {p q g : ℕ} (qp : 0 < q) :
    2^g ≤ (p-1)/q ↔ 2^g*q < p := by
  rw [Nat.le_div_iff_mul_le qp]
  have pos : 0 < 2^g*q := by positivity
  omega

theorem threshold : Tests z R g x ↔ 2^g ≤ capacity z R x := by
  have sp : 0 < WalletChartNaturalPorts.slope z x.1 := by
    rw [WalletChartSlopeEquality.slope_pow]
    positivity
  have cp : 0 < C x.2.r := by unfold C; positivity
  have qp : 0 < D*WalletChartNaturalPorts.slope z x.1*2^x.2.j := by
    unfold D
    positivity
  rw [Tests,fee_iff,capacity,le_min_iff,strict_div qp,strict_div cp]
  change (2^g*D*WalletChartNaturalPorts.slope z x.1*2^x.2.j < W*S z*3^19*3^x.2.h ∧ _) ↔ _
  simp only [Nat.mul_assoc]

theorem winner (z : Phys) (R : ℕ) :
    (∀ g, ¬Physical z R g) ∨
    ∃ x, x ∈ charts (book z) R ∧ Keep (book z) x ∧ 0 < capacity z R x ∧
      ∀ g, Physical z R g ↔ 2^g ≤ capacity z R x := by
  classical
  by_cases no : ∀ g, ¬Physical z R g
  · exact Or.inl no
  push Not at no
  obtain ⟨g,p⟩ := no
  obtain ⟨M,_,live,both⟩ := menu z R
  obtain ⟨y,hy,t⟩ := (both g).mp p
  obtain ⟨x,hx,best⟩ := Finset.exists_max_image M (capacity z R) ⟨y,hy⟩
  refine Or.inr ⟨x,(live x hx).1,(live x hx).2,?_,?_⟩
  · exact lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^g) ((threshold.mp t).trans (best y hy))
  intro a
  rw [both]
  constructor
  · rintro ⟨u,hu,ok⟩
    exact (threshold.mp ok).trans (best u hu)
  exact fun h => ⟨x,hx,threshold.mpr h⟩

#print axioms threshold
#print axioms winner

open WalletCriticalBookPrices (idx)
open WalletCriticalBookTransfer (Licensed)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
open WalletChartFaultTables (Mem)
open WalletChartFullOriginal (Guard full)

/-- The price test on the residue buys the actual matched donor
at the old rank, with the same saving g and both path witnesses. -/
theorem licensed (lic : Licensed z R) (c : x ∈ charts (book z) R) (t : Tests z R g x) :
    Guard (axis z R) ∧ ∃ n : ℕ, Uses (book z) R (n:ℤ) x ∧
      2^g*old (C n) < old (axis z R) ∧ PaidCrossed old (idx z R) := by
  obtain ⟨n,k,e,m,_,f,cash⟩ := witness c t
  have away : ∀ d, Mem z g d → 2^g*C (n:ℤ).toNat ≠ W*axis z R + d := by
    intro d _
    rw [Int.toNat_natCast]
    omega
  refine ⟨⟨z,x.1,R,x.2.j,x.2.h,k,(n:ℤ),g,rfl,lic,m,f,away⟩,n,e,?_⟩
  simpa only [Int.toNat_natCast] using full m f lic away

theorem all_licensed (z : Phys) (R : ℕ) (lic : Licensed z R) :
    ∃ M : Finset Ticket, M.card ≤ slots (ceiling (book z) R 1) ∧
      (∀ x ∈ M, x ∈ charts (book z) R ∧ Keep (book z) x) ∧
      (∀ g, Physical z R g ↔ ∃ x ∈ M, Tests z R g x) ∧
      ∀ g x, x ∈ M → Tests z R g x → Guard (axis z R) ∧
        ∃ n : ℕ, Uses (book z) R (n:ℤ) x ∧ 2^g*old (C n) < old (axis z R) ∧
          PaidCrossed old (idx z R) := by
  obtain ⟨M,sz,live,both⟩ := menu z R
  exact ⟨M,sz,live,both,fun _ x hx tx => licensed lic (live x hx).1 tx⟩

/-- Replacement preserves the requested saving even when the input
was a finite pair of parallel paths without a named chart. -/
theorem retained_receipt (lic : Licensed z R) (p : Physical z R g) :
    Guard (axis z R) ∧ ∃ (x : Ticket) (n : ℕ), Keep (book z) x ∧
      Uses (book z) R (n:ℤ) x ∧ 2^g*old (C n) < old (axis z R) ∧
      PaidCrossed old (idx z R) := by
  obtain ⟨M,_,live,both,pay⟩ := all_licensed z R lic
  obtain ⟨x,hx,t⟩ := (both g).mp p
  obtain ⟨guard,n,f⟩ := pay g x hx t
  exact ⟨guard,x,n,(live x hx).2,f⟩


/-- One fixed retained key and one fixed natural donor work simultaneously
at every saving attainable by any strictly funded parallel raw purchase. -/
theorem single_donor (z : Phys) (R : ℕ) (lic : Licensed z R) :
    (∀ g, ¬Physical z R g) ∨
    ∃ (x : Ticket) (n : ℕ), Keep (book z) x ∧ Uses (book z) R (n:ℤ) x ∧
      Guard (axis z R) ∧ PaidCrossed old (idx z R) ∧
      (∀ g, Physical z R g ↔ 2^g ≤ capacity z R x) ∧
      ∀ g, Physical z R g →
        2^g*C n < W*axis z R ∧ 2^g*old (C n) < old (axis z R) := by
  rcases winner z R with no|⟨x,c,k,pos,ok⟩
  · exact Or.inl no
  have base : Tests z R 0 x := threshold.mpr (by rw [pow_zero]; exact pos)
  obtain ⟨guard,n,e,_,paid⟩ := licensed lic c base
  refine Or.inr ⟨x,n,k,e,guard,paid,ok,?_⟩
  intro g p
  have t := threshold.mpr ((ok g).mp p)
  have cash : 2^g*C n < W*axis z R := by
    by_contra! debt
    have eq := WalletReceiptPruning.canonical e t.1 debt
    rw [eq] at debt
    exact t.2.not_ge debt
  obtain ⟨a,m,_,f⟩ := issued e t.1
  have away : ∀ d, Mem z g d → 2^g*C (n:ℤ).toNat ≠ W*axis z R + d := by
    intro d _
    rw [Int.toNat_natCast]
    omega
  refine ⟨cash,?_⟩
  simpa only [Int.toNat_natCast] using (full m f lic away).1

#print axioms single_donor

#print axioms licensed
#print axioms all_licensed
#print axioms retained_receipt
end CollatzConjecture.WalletLicensedMenu
