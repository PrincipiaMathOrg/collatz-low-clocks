import Collatz.Community.Ledger.TriplingDelayedPhysicalAncestor

namespace CollatzConjecture.DelayedUpperEscape
open Function TriplingForwardEndpointResidual
open private odd_tower iter_pos from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_at_sparse_of_wallet_labels from Collatz.Community.Ledger.TriplingFullHorizonResidual
open private J N M row paid_ray from Collatz.Community.Ledger.TriplingDelayedVisitorShare
open private excludes_two from Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
open private bank_charges word_charges from Collatz.Community.Ledger.TriplingDelayedPhysicalBankShare
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512

def R (B : ℕ) := TriplingFullHorizonResidual.Residual4 B ∧ ¬DelayedTwentyOneVisitor.Paid (B/144)

/-- Delayed visitors compare labels at the original sparse rank, including when R4 misses. -/
theorem paid_step : OneFamilyResidual.StepOn (fun B => DelayedTwentyOneVisitor.Paid (B/144)) := by
  intro P hp B bp sparse paid below
  have index : B=10+144*(B/144) := TriplingSparsePivotWallet.sparse_index sparse
  obtain ⟨j,r,w,t,z,hj,ap,run,phase,lb⟩ := paid
  have shape : B=10+144*(2*j) := index.trans (by rw [hj])
  have wp : 0<w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ap
  have pre : shortcutStep^[5] (9*B-1)=2^(r+21)*w-1 := by
    calc
      _ = 76+2187*j := shape ▸ DelayedTwentyOneVisitor.upper_five j
      _ = _ := by clear * - run; omega
  have meet : shortcutStep^[104+(r+21)+5] (9*B-1) = shortcutStep^[104+r] (2^r*w-1) := by
    rw [iterate_add_apply,pre,iterate_add_apply,odd_tower (r+21) w wp,
      iterate_add_apply,odd_tower r w wp,pow_add]
    rw [show 3^r*3^21*w=3^21*(3^r*w) by ring,phase]
    exact TwentyOneVisitor.tail t
  have sc : 77+2187*j=2097152*(2^r*w) := by rw [run,pow_add]; ring
  have cost : 196609*(2^r*w-1)≤B := by clear * - shape sc; omega
  have lower : B=3833582616141285418+2^62*z := index.trans lb
  have low : 196609*shortcutStep^[62] B≤B := by
    rw [lower]; exact (DelayedTwentyOneVisitor.lower_sixty_two z).le
  have upper := TriplingResidualFirstPassage.label hp (104+(r+21)+5) (9*B-1)
  rw [meet] at upper
  exact step_at_sparse_of_wallet_labels hp sparse below (iter_pos 62 B bp) ap low cost
    (TriplingResidualFirstPassage.label hp 62 B)
    (upper.trans (TriplingResidualFirstPassage.label hp (104+r) (2^r*w-1)).symm)

theorem collatz_iff_R : (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn R := by
  apply OneFamilyResidual.collatz_iff_stepOn_residual
  intro P hp B bp sparse off below
  by_cases paid : DelayedTwentyOneVisitor.Paid (B/144)
  · exact paid_step P hp B bp sparse paid below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B bp sparse (fun r4 => off ⟨r4,paid⟩) below

def k0 : ℕ := 1446714781996256998842891578434702524420175700896169673970
def B0 : ℕ := 10+144*k0

theorem source_facts : TriplingMersenneSupport.S B0 ∧ TwentyOneVisitor.Remaining k0 ∧
    DelayedTwentyOneVisitor.Paid k0 ∧ TriplingExactWordDecision.improved k0=false ∧
    B0.log2+1=198 := by
  let n := 4*B0-1
  let x := 6*B0-1
  have base : n=N+M*472 := by decide +kernel
  have ik : k0=2*(J+2^180*472) := by decide +kernel
  have live : FullHorizonOccupancy.Live n :=
    (FullHorizonOccupancy.live_iff_drops (by decide +kernel : 0<n)).mpr (by decide +kernel)
  have rr := row base live
  have sp : TriplingMersenneSupport.S B0 := by simpa only [B0,ik] using rr.1
  have miss : ¬forwardTest B0 (9*B0-1) := by simpa only [B0,ik] using rr.2
  have pay : DelayedTwentyOneVisitor.Paid k0 := ik ▸ paid_ray 472
  have earlier := excludes_two (J+2^180*472)
  rw [←ik] at earlier
  have xy : 2*x=3*n+1 := by decide +kernel
  have ph : x ≡ 32 [MOD 3^9] := by decide +kernel
  have free : ¬DelayedPhysicalBankShare.Charged n := by
    rintro ⟨z,d,eq,late,clock,_⟩
    have sam : z=x := by omega
    rw [sam] at clock
    have bits : (x+1).log2<2184 := by decide +kernel
    omega
  have old : ¬good k0 := by
    rintro ⟨_,f|w⟩
    · exact miss f
    · exact free (word_charges xy ph w)
  have noBank : TriplingExactWordDecision.improved k0=false := by
    cases h : TriplingExactWordDecision.improved k0 with
    | false => rfl
    | true =>
      unfold TriplingExactWordDecision.improved at h
      obtain f|b := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
      · exact False.elim (miss ((ResistantTwoBlockNative.forwardCheck_true ..).mp f))
      · have bank := (@TriplingExactWordDecision.bank_iff B0 x (by decide +kernel)).mp b
        exact False.elim (free (bank_charges (B:=B0) (by decide +kernel) rfl xy ph bank))
  exact ⟨sp,⟨⟨old,earlier.2⟩,earlier.1⟩,pay,noBank,by decide +kernel⟩

theorem strict_of_upper_miss (miss : TriplingShortAncestorResidual.shortAncestor B0 (9*B0-1)=false) :
    TriplingMersenneSupport.S B0 ∧ TriplingFullHorizonResidual.Residual4 B0 ∧ ¬R B0 := by
  obtain ⟨sp,_,pay,bank,_⟩ := source_facts
  have ix : B0/144=k0 := by decide +kernel
  have full := (DelayedPhysicalBankShare.remaining_recognizers pay bank).2.2
  exact ⟨sp,by simpa only [TriplingFullHorizonResidual.Residual4,ix] using full.trans miss,
    fun h => h.2 (ix ▸ pay)⟩

#print axioms paid_step
#print axioms collatz_iff_R
#print axioms source_facts
#print axioms strict_of_upper_miss
end CollatzConjecture.DelayedUpperEscape
