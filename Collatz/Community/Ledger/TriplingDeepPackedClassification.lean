import Collatz.Community.Ledger.TriplingPole78Table
import Collatz.Community.Ledger.TriplingFullHorizonNaturalCenters
import Collatz.Community.Ledger.TriplingDeepMersenneSpecials

namespace CollatzConjecture.TriplingDeepOriginalRowConsumer
open Function FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport
  TriplingPaperOccupancyCensus TriplingPole78ThreeRows

private theorem scanPrefixes_iff (k n d a : ℕ) :
    scanPrefixes k n d a = true ↔ ∀ i ≤ k, d*2^i ≤ a*shortcutSlope i n := by
  induction k generalizing n d a with
  | zero => simp [scanPrefixes,shortcutSlope]
  | succ k ih =>
    rw [scanPrefixes,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨h₀,hs⟩ (_|i) hi
      · simpa [shortcutSlope] using h₀
      · have h := hs i (by omega)
        rw [pow_succ,shortcutSlope]
        simpa only [mul_comm,mul_left_comm,mul_assoc] using h
    · intro h
      refine ⟨by simpa [shortcutSlope] using h 0 (by omega), ?_⟩
      intro i hi
      have h' := h (i+1) (by omega)
      rw [pow_succ,shortcutSlope] at h'
      simpa only [mul_comm,mul_left_comm,mul_assoc] using h'

private theorem contracting_of_scan_false {k n : ℕ} (h : scanPrefixes k n 1 1 = false) :
    ∃ i ≤ k, shortcutSlope i n < 2^i := by
  by_contra! h'
  have pass : scanPrefixes k n 1 1 = true := (scanPrefixes_iff ..).2 (by simpa using h')
  simp_all

/-- Exact natural parameterization of the pole. -/
theorem pole_parameter {k : ℕ} (h : 2^78 ∣ 243*k+17) :
    ∃ z, k=poleIndex+2^78*z := by
  have hz : 243*k+17 ≡ 0 [MOD 2^78] := by simpa only [Nat.ModEq,Nat.zero_mod] using Nat.mod_eq_zero_of_dvd h
  have h0 : 0 ≡ 243*poleIndex+17 [MOD 2^78] := by decide
  have hk : k ≡ poleIndex [MOD 2^78] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^78) 243=1)
      (Nat.ModEq.add_right_cancel' 17 (hz.trans h0))
  have hr : k%2^78=poleIndex := hk
  exact ⟨k/2^78,by rw [←hr,Nat.mod_add_div]⟩

private theorem row_possible {r : RequestRay} {t : ℕ}
    (h : parent r t ≡ poleParent [MOD 2^82]) : possible r=true := by
  have g : parent r t ≡ r.parentBase [MOD Nat.gcd r.parentStride (2^82)] :=
    Nat.add_modEq_left_iff.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
  exact decide_eq_true (g.symm.trans (h.of_dvd (Nat.gcd_dvd_right _ _)))

private theorem contracting_bound_on_ray {r : RequestRay} {t : ℕ}
    (hco : Guards r) (stop : scanPrefixes 35 (source r (checkedParameter r)) 1 1=false)
    (hp : parent r t ≡ poleParent [MOD 2^82]) (live : Live (source r t)) :
    parent r t ≤ 196609*(36*2^35) := by
  let h := binaryPart r
  let v := r.parentStride/2^h
  let w := checkedParameter r
  change r.parentStride=2^h*v ∧ Odd v ∧ h+35≤82 ∧ r.parentBase≤196609*r.sourceBase ∧
    r.parentStride≤196609*r.sourceStride ∧ parent r w ≡ poleParent [MOD 2^(h+35)] at hco
  obtain ⟨hv,odd,hlen,hC,hD,hw⟩ := hco
  have same := (hp.of_dvd (pow_dvd_pow 2 hlen)).trans hw.symm
  have de : r.parentStride*t ≡ r.parentStride*w [MOD 2^(h+35)] :=
    Nat.ModEq.add_left_cancel' r.parentBase same
  have uu : 2^h*(v*t) ≡ 2^h*(v*w) [MOD 2^h*2^35] := by
    rwa [←pow_add, ←Nat.mul_assoc, ←Nat.mul_assoc, ←hv]
  have mulmod := Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^h≠0) uu
  have tw : t ≡ w [MOD 2^35] := Nat.ModEq.cancel_left_of_coprime
    (odd.coprime_two_left.pow_left 35) mulmod
  obtain ⟨i,hi,loss⟩ := contracting_of_scan_false stop
  have sr : source r t ≡ source r w [MOD 2^i] :=
    ((tw.of_dvd (pow_dvd_pow 2 hi)).mul_left r.sourceStride).add_left r.sourceBase
  have loss' : shortcutSlope i (source r t)<2^i := by
    rw [slope_eq_of_modEq sr]; exact loss
  have cutoff : source r t≤36*2^35 := live_le_first_contraction_bound live loss' hi
  calc
    parent r t ≤ 196609*r.sourceBase+(196609*r.sourceStride)*t :=
      Nat.add_le_add hC (Nat.mul_le_mul_right t hD)
    _ = 196609*source r t := by unfold source; ring
    _ ≤ 196609*(36*2^35) := Nat.mul_le_mul_left _ cutoff

/-- Any contributing row in this binary class must be one of the three named
rays or have physical parent at most 243195616828588032. -/
theorem three_or_bounded (table : paperRequests.all allowed=true) {r : RequestRay} {t : ℕ}
    (hr : r∈paperRequests) (hp : parent r t ≡ poleParent [MOD 2^82]) (hl : Live (source r t)) :
    special r ∨ parent r t ≤ 243195616828588032 := by
  have ok := List.all_eq_true.mp table r hr
  have yes := row_possible hp
  simp only [allowed,yes,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  exact ok.imp_right (fun ⟨guard,stop⟩ => contracting_bound_on_ray guard stop hp hl)

private theorem three_of_check (table : paperRequests.all allowed=true) {r : RequestRay} {k t : ℕ}
    (hr : r∈paperRequests) (hh : 2^78 ∣ 243*k+17) (hp : parent r t=10+144*k) (hl : Live (source r t)) :
    special r := by
  obtain ⟨z,hz⟩ := pole_parameter hh
  have dy : parent r t ≡ poleParent [MOD 2^82] := by
    rw [hp,hz]
    change (10+144*(133081340225067203388437+302231454903657293676544*z))%4835703278458516698824704 =
      19163712992409677287934938%4835703278458516698824704
    omega
  rcases three_or_bounded table hr dy hl with yes | small
  · exact yes
  · rw [hp,hz] at small
    change 10+144*(133081340225067203388437+302231454903657293676544*z)≤243195616828588032 at small
    omega

theorem pole_surviving_rows {r : RequestRay} {k t : ℕ} (hr : r∈paperRequests)
    (hh : 2^78 ∣ 243*k+17) (hp : parent r t=10+144*k) (hl : Live (source r t)) : special r :=
  three_of_check pole_table_certificate.2 hr hh hp hl

private theorem positive_in_pole {r : RequestRay} {k u : ℕ} (hr : r∈paperRequests)
    (height : 2^78 ∣ 243*k+17) (atParent : parent r u=10+144*k) : 0 < source r u := by
  obtain ⟨z,hz⟩ := pole_parameter height
  have dy : parent r u ≡ poleParent [MOD 2^82] := by
    rw [atParent,hz]
    change (10+144*(133081340225067203388437+302231454903657293676544*z))%4835703278458516698824704 =
      19163712992409677287934938%4835703278458516698824704
    omega
  have ok := List.all_eq_true.mp pole_table_certificate.2 r hr
  have yes := row_possible dy
  simp only [allowed,yes,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  rcases ok with (rfl|rfl|rfl)|⟨g,_⟩
  · simp [source,ray0]
  · simp [source,ray12172]
  · simp [source,ray13203]
  · obtain ⟨_,_,_,cb,cs,_⟩ := g
    have bounds : parent r u ≤ 196609*source r u := calc
      _ ≤ 196609*r.sourceBase+(196609*r.sourceStride)*u := Nat.add_le_add cb (Nat.mul_le_mul_right _ cs)
      _ = _ := by unfold source;ring
    omega

theorem classification {L s e w k B : ℕ} (hL : 78 ≤ L) (hs : 0 < s)
    (he : e=2*3^(L+1)*s) (hw : 3^(L+2)*w+1=2^e) (hk : 243*k+17=2^L*w)
    (hB : B=10+144*k) :
    ∀ r ∈ paperRequests, ∀ u, parent r u=B →
      drops (source r u) (Nat.size (source r u)) (source r u)=false →
      source r u=4*B-1 := by
  subst B
  intro r hr u parent_eq survives
  have height : 2^78 ∣ 243*k+17 := by
    rw [hk]
    exact (pow_dvd_pow 2 hL).trans (dvd_mul_right _ _)
  have src_pos := positive_in_pole hr height parent_eq
  have hsize : (source r u).size = (source r u).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le src_pos.ne'))
  have live : Live (source r u) := (live_iff_drops src_pos).mpr (hsize ▸ survives)
  have rows := pole_surviving_rows hr height parent_eq live
  clear hr height live src_pos hsize
  rcases rows with row|one|two
  · subst r
    change 154+144*u=10+144*k at parent_eq
    change 615+576*u=4*(10+144*k)-1
    omega
  · have drops := TriplingDeepMersenneSpecials.special_drops hL hs he hw hk
      (r:=r) (Or.inl one) u parent_eq
    exact (Bool.noConfusion (survives.symm.trans drops))
  · have drops := TriplingDeepMersenneSpecials.special_drops hL hs he hw hk
      (r:=r) (Or.inr two) u parent_eq
    exact (Bool.noConfusion (survives.symm.trans drops))

theorem all_rows {L s e w k B : ℕ} (hL : 78 ≤ L) (hs : 0 < s)
    (he : e=2*3^(L+1)*s) (hw : 3^(L+2)*w+1=2^e) (hk : 243*k+17=2^L*w)
    (hB : B=10+144*k) :
    ∀ r ∈ paperRequests, ∀ u, parent r u=B →
      drops (source r u) (Nat.size (source r u)) (source r u)=false →
      ∀ i ≤ Nat.size (source r u),
        B < 196609 * shortcutStep^[i] (source r u) ∧
        ∀ c, 0 < c → c % 9=1 → rank Nat.size paperRequests 196609 c < B →
          shortcutStep^[i] (source r u) ≠ c ∧ shortcutStep^[i] (source r u) ≠ 9*c-1 :=
  TriplingDeepRowZeroWindow.all_rows_of_classification hL hs he hw hk hB
    (classification hL hs he hw hk hB)

#print axioms classification
#print axioms all_rows
end CollatzConjecture.TriplingDeepOriginalRowConsumer
