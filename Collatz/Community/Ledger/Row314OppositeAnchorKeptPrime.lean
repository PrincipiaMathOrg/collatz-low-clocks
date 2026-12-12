import Collatz.Community.Ledger.Row314OppositeAnchorCatalogue

/-! # The opposite-anchor companion-five caller is never `Kept'`

Part lean-aa087094ba2b, claim of note n-3c039b3943. For every `w`, the caller
`B w = parent (compFiveSource w) = 23840394310450 + 9*2^160*w` is never `Row314ShieldFloor.Kept'`,
and the receiver `R w = parent (compFiveReceiver w) = 23840394310450 + 2^134*3^15*w` is always
`Row314ShieldFloor.Promoted' Allowed`.

Catalogue facts, each by one `decide +kernel` pass in `Row314OppositeAnchorCatalogue`:
* no `JointCheap.Known` gate, `JointInterior.PathData` receipt or `Used` ticket meets either ray,
  so `LowDonors` and `FiveDonor` fail on both;
* the only `CarrySix.Book` gate meeting the caller ray is `b243_39[9]`, none meets the receiver ray;
  its forced source ray `111920006569692354006320591437664576944895951794 + 780347675986983564968617853796511465817266716672*k` is `Selected` (`ray243_39`) and not `CheapSix`,
  so `SixDonor` fails;
* when `B w = caller t` the buyer is `42382923218578 + 147456*2^150*u`, met by five book gates and no
  `Registered` receipt or `DirectImages` ray; the receiver's buyer ray `42382923218578 + 147456*2^124*3^11*w`
  is met by one gate (`b729_54[16]`). All six forced sources avoid `CheapSix`, hence `¬Shield` on both
  buyer rays, so `Floor'` fails on caller and receiver. -/

namespace CollatzConjecture.Row314OppositeAnchorKeptPrime
open ThreeHeightSixGateCertificates
open RebookedCrossedCuts (separated excludes)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314SixWithoutFive (Selected)
open Row314MiddleFootprints (SixDonor Allowed)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open Row314TariffBottom (parent)
open Row314Floor127PromotionAudit (caller buyer caller_chart buyer_chart)

open Row314OppositeAnchorCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem noTarget {g : Form} (ok : TargetsClear g = true) {b t : ℕ}
    (eq : b = g.constant+g.slope*t) (mem : Target b) : False := by
  obtain ⟨x,y⟩ := of_decide_eq_true ok
  rcases mem with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact miss x q t eq
  · exact miss y q t eq

private theorem congTarget {g : Form} (ok : TargetsClear g = true) {b : ℕ} (mem : Target b) :
    b % g.slope ≠ g.constant % g.slope := by
  obtain ⟨x,y⟩ := of_decide_eq_true ok
  rcases mem with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact excludes x q
  · exact excludes y q

private theorem noSource {g : Form} (ok : SourcesClear g = true) (t : ℕ) :
    ¬Source (value g t) := by
  obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := of_decide_eq_true ok
  rintro (⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩)
  · exact miss s0 q t h.symm
  · exact miss s1 q t h.symm
  · exact miss s2 q t h.symm
  · exact miss s3 q t h.symm
  · exact miss s4 q t h.symm
  · exact miss s5 q t h.symm
  · exact miss s6 q t h.symm

private theorem noCheap {b : ℕ} (cheap : CheapSix b) : ¬Source b := by
  rcases cheap with ⟨_,rs,reg,r,mem,t,rfl⟩ | ⟨_,a,f,gs,reg,g,mem,t,_,rfl⟩ | image
  · exact noSource (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ticketsTest reg) r mem)).1 t
  · exact noSource (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (bookTest reg) g mem)).1 t
  · intro src
    rcases src with ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ | ⟨q,h⟩ <;> cases image <;>
      exact rawMiss h (by decide +kernel)

/-! ## LowDonors and FiveDonor -/

private theorem offLow {b : ℕ} (mem : Target b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact congTarget (List.all_eq_true.mp (cheapTest known) g hg) mem hit
  · exact congTarget (List.all_eq_true.mp (pathTest path) r hr) mem hit

private theorem noFive {b : ℕ} (mem : Target b) : ¬Row314MiddleOwnOne.FiveDonor b := by
  rintro ⟨_,rs,used,r,hr,t,eq⟩
  exact noTarget (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ticketsTest used) r hr)).2 eq mem

private theorem sourceOfEdge {b c : ℕ} (edge : Row314CarrySix.Edge b c) (tar : Target c) :
    Source b ∧ Selected ((b-946)/4608) := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  obtain ⟨x,y,_,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (bookTest reg) g mem)).2
  rcases tar with ⟨q,h⟩ | ⟨q,h⟩
  · rcases x with sep | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b243_39, gate 9
      simp only [value,gc,gs',aB,hB] at h
      obtain ⟨k,rfl⟩ := solve h 99951423333987370333148104779007145334018 696898287454081973172991196020261297061888 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      constructor
      · exact (Or.inl ⟨k,by omega⟩)
      · rw [show (1300402+1119744*(99951423333987370333148104779007145334018+696898287454081973172991196020261297061888*k)-946)/4608 =
          39+243*(99951423333987370333148104779007145334019+696898287454081973172991196020261297061888*k) by omega]
        exact .of0 (.ray243_39 _)
  · exact False.elim (miss y q t h.symm)

private theorem noSix {c : ℕ} (target : Target c) : ¬SixDonor c := by
  rintro ⟨b,early,edge⟩
  obtain ⟨source,sel⟩ := sourceOfEdge edge target
  exact early.elim (fun cheap => noCheap cheap source) (fun reject => reject sel)

/-! ## Shield on the buyer rays -/

private theorem buyerSource {b c : ℕ} (edge : Row314CarrySix.Edge b c) (tar : Buyer c) : Source b := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  obtain ⟨_,_,x,y⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (bookTest reg) g mem)).2
  rcases tar with ⟨q,h⟩ | ⟨q,h⟩
  · rcases x with sep | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩ | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b729_54, gate 16
      simp only [value,gc,gs',aY,hYB] at h
      obtain ⟨k,rfl⟩ := solve h 3244 2854495385411919762116571938898990272765493248 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      exact (Or.inr (Or.inl ⟨k,by omega⟩))
    · -- b2187_674, gate 6
      simp only [value,gc,gs',aY,hYB] at h
      obtain ⟨k,rfl⟩ := solve h 102380806303077836834084222990999647946171956667 182687704666362864775460604089535377456991567872 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      exact (Or.inr (Or.inr (Or.inl ⟨k,by omega⟩)))
    · -- b243_203, gate 4
      simp only [value,gc,gs',aY,hYB] at h
      obtain ⟨k,rfl⟩ := solve h 249204984960957483707314503966392950908799110215 365375409332725729550921208179070754913983135744 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,by omega⟩))))
    · -- b6561_858, gate 12
      simp only [value,gc,gs',aY,hYB] at h
      obtain ⟨k,rfl⟩ := solve h 142371440967400428923980476551262219238677590112 182687704666362864775460604089535377456991567872 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,by omega⟩)))))
    · -- b19683_12894, gate 7
      simp only [value,gc,gs',aY,hYB] at h
      obtain ⟨k,rfl⟩ := solve h 15864972672009117133215262438845620037104814314 91343852333181432387730302044767688728495783936 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,by omega⟩))))))
  · rcases y with sep | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · -- b729_54, gate 16
      simp only [value,gc,gs',aY,hYR] at h
      obtain ⟨k,rfl⟩ := solve h 3244 42535295865117307932921825928971026432 (by decide) (by decide +kernel)
        (by decide) (by decide +kernel)
      simp only [value,fc,fs]
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k,by omega⟩))))))

private theorem noDirect {b : ℕ} (h : Row314RepriceLower.DirectImages b) : ¬Buyer b := by
  rintro (⟨q,eq⟩ | ⟨q,eq⟩) <;> cases h <;> exact rawMiss eq (by decide +kernel)

private theorem noInterior {b c : ℕ} (edge : Row314ConditionalInterior.Transition b c) : ¬Buyer c := by
  obtain ⟨_,f,rs,reg,r,mem,t,_,rfl⟩ := edge
  obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp (interiorTest reg) r mem)
  rintro (⟨q,h⟩ | ⟨q,h⟩)
  · exact miss a q t h.symm
  · exact miss b q t h.symm

private theorem clear {c : ℕ} (h : Shield c) : ¬Buyer c := by
  cases h with
  | seed _ via =>
    rcases via with direct | ⟨b,cheap,edge⟩
    · exact noDirect direct
    · exact fun tar => noCheap cheap (buyerSource edge tar)
  | next _ edge => exact noInterior edge

/-! ## Residue facts -/

private theorem not_raised {b : ℕ} (p : b%2304=2098) (q : b%4608=4402) (r : b%9216=9010) :
    ¬Row314OwnThreeFourFive.Raised b := by
  rintro (own3|own4|own5|special)
  · omega
  · omega
  · omega
  have cut:=congrArg (fun n : ℕ => n%9216) special
  rw [Nat.mod_mod_of_dvd _ (by decide : 9216∣9437184)] at cut
  omega

private theorem middle_residue {b : ℕ} (image : Row314RaisedFiveLower.MiddleImages b) : b%9216≠9010 := by
  cases image <;> omega

private theorem not_old {b : ℕ} (r : b%9216=9010) (h : b%288=82) (idx : ((b-82)/288)%32=31) (u : ℕ) :
    b ≠ parent (1007+1728*u) := by
  intro e
  change b = 82+288*(1007+1728*u) at e
  omega

/-- Everything except `Keep` needed for `Promoted' Allowed` on a target point
whose buyers (if it is a `caller`) lie on the buyer rays. -/
private theorem promoted_of {b : ℕ} (mem : Target b) (keep : Row314StratifiedPrice.Keep LowDonors Donors b)
    (form : ∃ n, b = 23840394310450 + 9216*n)
    (buy : ∀ t, b = 36658+82944*t → Buyer (65170+147456*t)) :
    Row314ShieldFloor.Promoted' Allowed b := by
  obtain ⟨n,hn⟩ := form
  have p : b%2304=2098 := by omega
  have q : b%4608=4402 := by omega
  have r : b%9216=9010 := by omega
  have h : b%288=82 := by omega
  have idx : ((b-82)/288)%32=31 := by omega
  refine ⟨p, not_raised p q r, keep, ?_, ?_⟩
  · rintro (low | ⟨t,eq,shield⟩ | ⟨u,eq,_⟩)
    · exact offLow mem low
    · rw [caller_chart] at eq
      have hb := buy t eq
      rw [← buyer_chart] at hb
      exact clear shield hb
    · exact not_old r h idx u eq
  · intro hit
    rcases hit with six | five | image | ⟨u,eq,_⟩
    · exact noSix mem six
    · exact noFive mem five
    · exact middle_residue image r
    · exact not_old r h idx u eq

/-! ## The two rays -/

private theorem caller_buyer {w t : ℕ} (eq : aB+hB*w = 36658+82944*t) : Buyer (65170+147456*t) := by
  have hB' : hB = 9216*2^150 := by norm_num
  have hY' : hYB = 147456*2^150 := by norm_num
  rw [hB', Nat.mul_assoc] at eq
  generalize hP : (2:ℕ)^150 = P at eq
  have cop : Nat.Coprime 9 P := by rw [← hP]; exact Nat.Coprime.pow_right _ (by norm_num)
  have d : 9 ∣ P*w := ⟨t - 287427593, by simp only [aB] at eq; omega⟩
  obtain ⟨u,rfl⟩ := Nat.Coprime.dvd_of_dvd_mul_left cop d
  refine Or.inl ⟨u, ?_⟩
  rw [hY', Nat.mul_assoc, hP]
  have e2 : P*(9*u) = 9*(P*u) := by ring
  rw [e2] at eq
  simp only [aB, aY] at eq ⊢
  omega

private theorem receiver_buyer {w t : ℕ} (eq : aB+hR*w = 36658+82944*t) : Buyer (65170+147456*t) := by
  have hR' : hR = 82944*(2^124*3^11) := by norm_num
  have hY' : hYR = 147456*(2^124*3^11) := by norm_num
  rw [hR', Nat.mul_assoc] at eq
  refine Or.inr ⟨w, ?_⟩
  rw [hY', Nat.mul_assoc]
  generalize (2:ℕ)^124*3^11*w = Z at eq ⊢
  simp only [aB, aY] at eq ⊢
  omega

theorem caller_promoted (w : ℕ)
    (keep : Row314StratifiedPrice.Keep LowDonors Donors (aB+hB*w)) :
    Row314ShieldFloor.Promoted' Allowed (aB+hB*w) := by
  refine promoted_of (Or.inl ⟨w,rfl⟩) keep ⟨2^150*w, ?_⟩ (fun t eq => caller_buyer eq)
  rw [show hB = 9216*2^150 by norm_num, Nat.mul_assoc]

theorem caller_not_kept (w : ℕ) : ¬Row314ShieldFloor.Kept' (aB+hB*w) :=
  fun k => k.2 (caller_promoted w k.1)

private theorem receiver_index (w : ℕ) :
    aB+hR*w = Row314IndependentUnitFloor.receiver (1622+2^124*w) := by
  show _ = 82+288*(127+288*(95159+177147*(1622+2^124*w)))
  simp only [aB,hR]; ring

theorem receiver_promoted (w : ℕ) : Row314ShieldFloor.Promoted' Allowed (aB+hR*w) := by
  have keep : Row314StratifiedPrice.Keep LowDonors Donors (aB+hR*w) := by
    rw [receiver_index]; exact Row314IndependentUnitFloor.keep _
  refine promoted_of (Or.inr ⟨w,rfl⟩) keep ⟨2^124*3^13*w, ?_⟩ (fun t eq => receiver_buyer eq)
  rw [show hR = 9216*(2^124*3^13) by norm_num, Nat.mul_assoc]

/-- The requested statement (n-3c039b3943), in fact for every `w`. -/
theorem never_kept (w : ℕ) (_ : 0 < w) :
    ¬ Row314ShieldFloor.Kept' (parent (Row314OppositeAnchorPayments.compFiveSource w)) ∧
    Row314ShieldFloor.Promoted' Allowed (parent (Row314OppositeAnchorPayments.compFiveReceiver w)) := by
  rw [caller_eq, receiver_eq]
  exact ⟨caller_not_kept w, receiver_promoted w⟩

#print axioms caller_not_kept
#print axioms receiver_promoted
#print axioms never_kept
end CollatzConjecture.Row314OppositeAnchorKeptPrime
