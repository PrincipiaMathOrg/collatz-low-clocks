import Collatz.Community.Ledger.Row314LiveOwnerGraph
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314MiddleQuarterCriterion
/-!
# No terminal discount for the first straight helper

At the actual original tariff, an eligible residual companion-five owner
must satisfy Keep. All 40 candidate owner rays miss the entire necessary
geometry. We check every footprint gate, together with the extra
progression obtained by inverting the possible legacy overlap.
-/

/-!
# Owner residues for the two legacy progressions

Each owner stride is divisible by both progression strides. Hence a
single residue check for each ray suffices to discard the first
progression and isolate one possible overlap on the second.
-/

namespace CollatzConjecture.Row314LiveOwners

private theorem residue {p : Ray} {c r m : ℕ} (hm : m ∣ p.2)
    (hc : c % m = r) (h : On p c) : p.1 % m = r := by
  have q : c ≡ p.1 [MOD p.2] := h
  have e : p.1 % m = c % m := (q.of_dvd hm).symm
  exact e.trans hc

theorem no_image {t : ℕ} (h : Owner (82+288*(1007+1728*t))) : False := by
  have cert : ∀ p ∈ base, 497664 ∣ p.2 ∧ p.1 % 497664 ≠ 290098 := by
    decide +kernel
  obtain ⟨p,hp,onp⟩ := h
  obtain ⟨hm,ne⟩ := cert p hp
  exact ne (residue hm (by omega) onp)

theorem only_legacy {t : ℕ} (h : Owner (82+288*(127+288*t))) :
    On extra (82+288*(226+512*t)) := by
  have cert : ∀ p ∈ base, 82944 ∣ p.2 ∧
      (p.1 % 82944 = 36658 → p = (47380212467506,169075682574336)) := by
    decide +kernel
  obtain ⟨p,hp,onp⟩ := h
  obtain ⟨hm,unique⟩ := cert p hp
  have eq := unique (residue hm (by omega) onp)
  subst p
  norm_num [On,extra] at onp ⊢
  omega

#print axioms no_image
#print axioms only_legacy

end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners

theorem phase {c C : ℕ} (val : 3^32*c + 10138958391808819886 = 2^60*C) :
    On target c := by
  have h : 3^32*c + 10138958391808819886 ≡ 0 [MOD 134217728] := by
    rw [val]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) C)
  have t : 3^32*c ≡ 3^32*25753682 [MOD 134217728] :=
    Nat.ModEq.add_right_cancel' 10138958391808819886 (h.trans (by decide))
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 134217728 (3^32) = 1) t

#print axioms phase
end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners
open ThreeHeightSixGateCertificates

set_option maxHeartbeats 40000000
set_option maxRecDepth 40000

def apart (p : Ray) (f : Form) : Bool :=
  let d := Nat.gcd p.2 f.slope
  !(p.1%d == f.constant%d)

theorem sep {c : ℕ} {p : Ray} {f : Form} (w : On p c)
    (h : apart p f = true) (paid : c%f.slope=f.constant%f.slope) : False := by
  have a : c ≡ p.1 [MOD p.2] := w
  have b : c ≡ f.constant [MOD f.slope] := paid
  have t := ((a.of_dvd (Nat.gcd_dvd_left p.2 f.slope)).symm.trans
    (b.of_dvd (Nat.gcd_dvd_right p.2 f.slope)))
  simp only [apart,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  exact h t

def test (g : Gate) : Bool := base.all (fun p => apart p g.form)
def testMore (g : Gate) : Bool := test g && apart extra g.form

theorem miss {c : ℕ} {g : Gate} (o : Owner c) (t : test g = true)
    (paid : c%g.form.slope=g.form.constant%g.form.slope) : False := by
  obtain ⟨p,h,w⟩ := o
  exact sep w (List.all_eq_true.mp t p h) paid

private theorem all_known {gs : List Gate} (h : Row314JointCheap.Known gs) :
    gs.all test = true := by
  cases h <;> decide +kernel

private theorem all_inside {rs : List Row314FootInterior.Receipt}
    (h : Row314JointInterior.PathData rs) :
    rs.all (fun r => test r.gate) = true := by
  cases h <;> decide +kernel

theorem no_donor {c : ℕ} (o : Owner c) :
    ¬ (Row314JointCheap.ExtraCheap c ∨ Row314JointInterior.Donors c) := by
  rintro (⟨_,a,g,m,u⟩|⟨_,a,r,m,u⟩)
  · exact miss o (List.all_eq_true.mp (all_known a) g m) u
  · exact miss o (List.all_eq_true.mp (all_inside a) r m) u

private theorem all_foot {gs : List Gate} (h : Row314FootRank.CompanionBook gs) :
    gs.all testMore = true := by
  cases h <;> decide +kernel

theorem no_foot {c : ℕ} (o : Owner c ∨ On extra c) : ¬ Row314FootRank.Foot c := by
  rintro ⟨_,a,g,m,u⟩
  have t := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (all_foot a) g m)
  exact o.elim (fun w => miss w t.1 u) (fun w => sep w t.2 u)

#print axioms no_donor
#print axioms no_foot
end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners

/-- Neither a low-price source nor a protected middle-price book can
support any possible source parent of a c₀ discount. -/
theorem no_keep {c : ℕ} (o : Owner c) :
    ¬ Row314TwoFamilyIndependentPointed.Keep c := by
  intro k
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp k with
    (low | ⟨t,he,old⟩ | ⟨t,he,_⟩) | book | ⟨t,he,_⟩
  · exact no_donor o (Row314LocalizedFootprints.lowDonors_subset low)
  · rw [he] at o
    exact no_foot (Or.inr (only_legacy (t:=t) o)) old
  · rw [he] at o
    exact no_image (t:=t) o
  · exact no_foot (Or.inl o) book
  · rw [he] at o
    exact no_image (t:=t) o

#print axioms no_keep
end CollatzConjecture.Row314LiveOwners

namespace CollatzConjecture.Row314LiveOwners

open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CrossedFloorBatchCriterion (weight)
open private own_floor from Collatz.Community.Ledger.Row314MiddleQuarterCriterion

set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 8192

/-- Rebase the selected graph header at its actual source parameter. -/
private theorem terminal_owner {h c : ℕ} (hit : On target c) (five : h%8=7)
    (term : Row314CostedPointed.terminal h c) : Owner (parent h) := by
  obtain ⟨⟨i,d,z⟩,chosen,used,_⟩ := term
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have phys : value d.form z = parent h :=
    addr.trans (Row314OwnTwoLift.compFive_parent five).symm
  rw [← phys]
  exact graph_owner hdr used hit

/-- A residual companion-five source must satisfy Keep. The graph
pullback puts that same source on a ray where Keep is excluded. -/
theorem no_discount {Extra : ℕ → Prop} {c : ℕ} (hit : On target c) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra c := by
  rintro ⟨_,h,_,res,five,term,_⟩
  apply no_keep (terminal_owner hit five term)
  rcases res.1 with ⟨even,_⟩ | ⟨_,keep⟩
  · omega
  · exact keep

/-- Lower bound in the original crossed-floor batch weight. -/
theorem literal {c : ℕ} (hit : On target c) (row : c%288=82) :
    K*(2^30*c) ≤ weight c := by
  classical
  have one : c%576=82 := by
    have bits : c%134217728=25753682 := hit
    have mod64 : c % 64 = 18 := by
      rw [← Nat.mod_mod_of_dvd c (show 64 ∣ 134217728 by decide), bits]
    clear bits hit
    omega
  have floor : 2^30*c ≤ Row314TwoFamilyIndependentFootprints.weight
      ThreeRow224Closed.scale c := own_floor one
  delta Row314CrossedFloorBatchCriterion.weight
  delta Row314CostedPointed.weight
  rw [Row314CostlyTerminalLift.at_retained (no_discount hit)]
  exact Nat.mul_le_mul_left K floor

/-- The exact c₀ candidate costs strictly more than the quoted buyer. -/
theorem c0_excluded {C c B : ℕ} (big : 128 ≤ C) (row : c%288=82)
    (val : 3^32*c+10138958391808819886=2^60*C)
    (buyer : 3^18*B+10131568286=2^36*C)
    (quote : weight B=K*(2^30*B)) : weight B < weight c := by
  rw [quote]
  clear quote
  have lt : B < c := by
    clear row
    norm_num at val buyer
    linarith only [big,val,buyer]
  have scaled := Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 2^30)
  exact (Nat.mul_lt_mul_of_pos_left scaled (Nat.succ_pos _)).trans_le
    (literal (phase val) row)

#print axioms no_discount
#print axioms literal
#print axioms c0_excluded

end CollatzConjecture.Row314LiveOwners
