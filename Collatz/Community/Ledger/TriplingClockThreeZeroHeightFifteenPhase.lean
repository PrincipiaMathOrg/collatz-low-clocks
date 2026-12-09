import Collatz.Community.Ledger.TriplingClockThreeZeroHeightOne

/-! Complete cofactor phase1mod4 at internal height15 of external303 H1.
The imported height-one module retains its accepted source and declarations.
Every helper is paid under the same original Below and38interval. -/
namespace CollatzConjecture.TriplingClockThreeZeroHeightOne
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingSelectiveValuationRank (weight)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 1200000

private def phase15Helpers : List Form := [(62521336,127401984),(66764728,136048896),(325630,663552),(651259,1327104),(1099000,2239488)]
private def phase15Allowed (x : Form) : Bool := decide (x∈phase15Helpers)
private theorem phase15_lower_checked : follow phase15Allowed (2058315,4194304)
    (digits "OOHOHHHHHHHHHHHHHHHH")=some (53,108) := by decide +kernel
private theorem phase15_upper_checked : follow phase15Allowed (6946813,14155776)
    (digits "OHHIOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOHHIDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")=some (27135,55296) := by decide +kernel

private theorem phase15_affine {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free213 : permit bl (3070,4608)=true)
    (free303 : permit bl (6139,9216)=true) (k : ℕ)
    (below : TriplingAgreementBelowWith (weight bl) P (2058315+4194304*k))
    (interval : ∀ x : ℕ, 0 < x → 38*x < (2058315+4194304*k) → (P x ↔ P 1)) :
    P (2058315+4194304*k) ↔ P (6946813+14155776*k) := by
  have floor : (2058315+4194304*k) ≤ weight bl (2058315+4194304*k) := by
    rw [weight,if_neg (by omega : (2058315+4194304*k)%576≠568)]
    unfold TriplingChargedClassRank.rank
    split <;> omega
  have fees : ∀ c∈phase15Helpers, weight bl (value c k)<weight bl (2058315+4194304*k) := by
    intro c member
    simp only [phase15Helpers,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    · change weight bl (62521336+127401984*k) < _
      have price := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
        (n:=(62521336+127401984*k)) (a:=17) (b:=2) (q:=53+108*k)
        (by decide) (by decide) (by omega) (by ring)
      norm_num at price
      omega
    · change weight bl (66764728+136048896*k) < _
      have price := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
        (n:=(66764728+136048896*k)) (a:=6) (b:=9) (q:=53+108*k)
        (by decide) (by decide) (by omega) (by ring)
      norm_num at price
      omega
    · change weight bl (325630+663552*k) < _
      have price := TriplingSelectiveValuationRank.prices bl (3070,4608) (70+144*k) free213
      change weight bl (3070+4608*(70+144*k)) ≤ 3070+4608*(70+144*k) at price
      rw [show 3070+4608*(70+144*k)=(325630+663552*k) by ring] at price
      omega
    · change weight bl (651259+1327104*k) < _
      have price := TriplingSelectiveValuationRank.prices bl (6139,9216) (70+144*k) free303
      change weight bl (6139+9216*(70+144*k)) ≤ 6139+9216*(70+144*k) at price
      rw [show 6139+9216*(70+144*k)=(651259+1327104*k) by ring] at price
      omega
    · change weight bl (1099000+2239488*k) < _
      have price := TriplingSelectiveValuationRank.minus_eight_price (bl:=bl)
        (n:=(1099000+2239488*k)) (a:=8) (b:=4) (q:=53+108*k)
        (by decide) (by decide) (by omega) (by ring)
      norm_num at price
      omega
  have gate : ∀ c : Form, 0<value c k → value c k%9=1 → phase15Allowed c=true →
      (P (value c k) ↔ P (9*value c k-1)) := by
    intro c positive admitted allowed
    have member : c∈phase15Helpers := by
      simpa only [phase15Allowed,decide_eq_true_eq] using allowed
    exact below _ positive admitted (fees c member)
  have low := walk_label hp (afford:=phase15Allowed) (k:=k) gate
    (digits "OOHOHHHHHHHHHHHHHHHH") (2058315,4194304) (53,108) phase15_lower_checked
  have high := walk_label hp (afford:=phase15Allowed) (k:=k) gate
    (digits "OHHIOOOOOOOOOOOOOOOHODDIIIIIIIIIIIIIIIIOODDDGOOOHHOOHHHOOOOHODDIIIRHHHIIIIIIIIIOOOOOOOOOOOOHHIDIIIIIIIIIIIODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") (6946813,14155776) (27135,55296) phase15_upper_checked
  change P (2058315+4194304*k) ↔ P (53+108*k) at low
  change P (6946813+14155776*k) ↔ P (27135+55296*k) at high
  exact low.trans ((interval _ (by omega) (by omega)).trans
    ((interval _ (by omega) (by omega)).symm.trans high.symm))

/-- The entire odd-cofactor phase q=1mod4 at internal height15.
The height ladder15->16->12->11->9 preserves the original Below and interval.
The two ordinary transfers, prior four-height ladder, and quarter merger
are replayed in one certificate; all five actual helper prices are proved. -/
theorem height_fifteen_phase_one {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (free213 : permit bl (3070,4608)=true)
    (free303 : permit bl (6139,9216)=true) {B q : ℕ}
    (shape : 27*B+23=1048576*q) (phase4 : q%4=1)
    (below : TriplingAgreementBelowWith (weight bl) P B)
    (interval : ∀ x : ℕ, 0 < x → 38*x < B → (P x ↔ P 1)) :
    P B ↔ P (131072*q-3) := by
  have eqQ : q=53+108*(q/108) := by omega
  have eqB : B=2058315+4194304*(q/108) := by omega
  have eqU : 131072*q-3=6946813+14155776*(q/108) := by omega
  rw [eqB] at below interval ⊢
  rw [eqU]
  exact phase15_affine hp free213 free303 (q/108) below interval

#print axioms height_fifteen_phase_one
end CollatzConjecture.TriplingClockThreeZeroHeightOne
