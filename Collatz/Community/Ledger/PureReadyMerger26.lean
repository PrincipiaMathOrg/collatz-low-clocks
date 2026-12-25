import Collatz.Community.Ledger.PureMersenneMergePackets

namespace CollatzConjecture.PureReadyMerger26
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B L)
open private affine sameLabel power_split from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape merge from Collatz.Community.Ledger.PureMersenneMergePackets
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

-- B reaches the lower prepared Mersenne label without any gate purchase.
theorem lower_prepared (t : ℕ) : shortcutStep^[5] (B t)=shortcutStep (L t 4) := by
  let w := (2:ℕ)^(a t-5)
  have hw : 0<w := by unfold w; positivity
  have hp : (2:ℕ)^a t=2^5*w := power_split (by unfold a; omega)
  have hj : (2:ℕ)^(a t-4)=2*w := by
    unfold w
    rw [← pow_succ']
    congr 1
    unfold a; omega
  have x : B t=20+2^5*(1*(w-1)) := by unfold B; rw [hp]; omega
  have y : L t 4=1+2^1*(1*(w-1)) := by unfold L; rw [hj]; omega
  have lo := affine 5 20 1 2 3 (by decide +kernel) (by decide +kernel) (w-1)
  have hi := affine 1 1 1 2 3 (by decide +kernel) (by decide +kernel) (w-1)
  change shortcutStep^[5] (B t)=shortcutStep^[1] (L t 4)
  rw [x,y,lo,hi]

private def expStep (e : ℕ) (b : Bool) : ℕ := e+e+(if b then 1 else 0)
private def resStep (m z : ℕ) (b : Bool) : ℕ := (z*z*(if b then 3 else 1))%m
private theorem fold_mod (m : ℕ) (bits : List Bool) (e z : ℕ)
    (hz : (3:ℕ)^e ≡ z [MOD m]) :
    (3:ℕ)^(bits.foldl expStep e) ≡ bits.foldl (resStep m) z [MOD m] := by
  induction bits generalizing e z with
  | nil => exact hz
  | cons b bits ih =>
    simp only [List.foldl_cons]
    apply ih
    cases b
    · change (3:ℕ)^(e+e+0) ≡ (z*z*1)%m [MOD m]
      rw [Nat.add_zero,pow_add,Nat.mul_one]
      exact (hz.mul hz).trans (by simp [Nat.ModEq])
    · change (3:ℕ)^(e+e+1) ≡ (z*z*3)%m [MOD m]
      rw [pow_succ,pow_add]
      exact ((hz.mul hz).mul_right 3).trans (by simp [Nat.ModEq])

private theorem fold_cert (bits : List Bool) (r R : ℕ)
    (he : bits.foldl expStep 0=r) (hr : bits.foldl (resStep (2^26)) 1=R) :
    (3:ℕ)^r ≡ R [MOD 2^26] := by
  have h := fold_mod (2^26) bits 0 1 (by simp [Nat.ModEq])
  rwa [he,hr] at h

private theorem cycle : (3:ℕ)^16777216 ≡ 1 [MOD 2^26] :=
  fold_cert [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 16777216 1 (by decide +kernel) (by decide +kernel)

private theorem actual_contact (h r R u s : ℕ) (phase : h%16777216=r)
    (base : (3:ℕ)^r ≡ R [MOD 2^26]) (pos : 0<R) (small : R<2^26)
    (b0 : shortcutStep^[26] (R-1)=u)
    (s0 : 3^shortcutOddCount 26 (R-1)*1=s)
    (b1 : shortcutStep^[26] (59049*R-1)=u)
    (s1 : 3^shortcutOddCount 26 (59049*R-1)*59049=s) :
    shortcutStep^[26] (3^h-1)=shortcutStep^[26] (3^(h+10)-1) := by
  obtain ⟨z,hz⟩ := power_shape 26 16777216 r R h phase base cycle small
  have e0 : (3:ℕ)^h-1=(R-1)+2^26*(1*z) := by rw [hz]; omega
  have e1 : (3:ℕ)^(h+10)-1=(59049*R-1)+2^26*(59049*z) := by
    rw [pow_add,hz,show (3:ℕ)^10=59049 by decide]
    omega
  rw [e0,e1,affine 26 (R-1) 1 u s b0 s0 z,affine 26 (59049*R-1) 59049 u s b1 s1 z]

theorem phase_923436 (t : ℕ) (phase : t%8388608=923436) :
    shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
  have ph : (a t-14)%16777216=10615926 := by unfold a; omega
  have base : (3:ℕ)^10615926 ≡ 34518937 [MOD 2^26] :=
    fold_cert [true,false,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,true,true,false] 10615926 34518937 (by decide +kernel) (by decide +kernel)
  have h := actual_contact (a t-14) 10615926 34518937 273359 531441 ph base
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rwa [show a t-14+10=a t-4 by unfold a; omega] at h

theorem phase_1598736 (t : ℕ) (phase : t%8388608=1598736) :
    shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
  have ph : (a t-14)%16777216=4854078 := by unfold a; omega
  have base : (3:ℕ)^4854078 ≡ 2176825 [MOD 2^26] :=
    fold_cert [true,false,false,true,false,true,false,false,false,false,true,false,false,false,true,false,false,true,true,true,true,true,false] 4854078 2176825 (by decide +kernel) (by decide +kernel)
  have h := actual_contact (a t-14) 4854078 2176825 51716 1594323 ph base
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rwa [show a t-14+10=a t-4 by unfold a; omega] at h

theorem phase_3525644 (t : ℕ) (phase : t%8388608=3525644) :
    shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
  have ph : (a t-14)%16777216=14589494 := by unfold a; omega
  have base : (3:ℕ)^14589494 ≡ 5106329 [MOD 2^26] :=
    fold_cert [true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,false,false,false,true,true,false,true,true,false] 14589494 5106329 (by decide +kernel) (by decide +kernel)
  have h := actual_contact (a t-14) 14589494 5106329 121313 1594323 ph base
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rwa [show a t-14+10=a t-4 by unfold a; omega] at h

theorem phase_4729868 (t : ℕ) (phase : t%8388608=4729868) :
    shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
  have ph : (a t-14)%16777216=10182198 := by unfold a; omega
  have base : (3:ℕ)^10182198 ≡ 22866585 [MOD 2^26] :=
    fold_cert [true,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,false] 10182198 22866585 (by decide +kernel) (by decide +kernel)
  have h := actual_contact (a t-14) 10182198 22866585 543248 1594323 ph base
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rwa [show a t-14+10=a t-4 by unfold a; omega] at h

theorem phase_5084432 (t : ℕ) (phase : t%8388608=5084432) :
    shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
  have ph : (a t-14)%16777216=28990 := by unfold a; omega
  have base : (3:ℕ)^28990 ≡ 62437177 [MOD 2^26] :=
    fold_cert [true,true,true,false,false,false,true,false,false,true,true,true,true,true,false] 28990 62437177 (by decide +kernel) (by decide +kernel)
  have h := actual_contact (a t-14) 28990 62437177 1483337 1594323 ph base
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rwa [show a t-14+10=a t-4 by unfold a; omega] at h

theorem phase_5317904 (t : ℕ) (phase : t%8388608=5317904) :
    shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
  have ph : (a t-14)%16777216=15438142 := by unfold a; omega
  have base : (3:ℕ)^15438142 ≡ 2045753 [MOD 2^26] :=
    fold_cert [true,true,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,false,true,true,true,true,true,false] 15438142 2045753 (by decide +kernel) (by decide +kernel)
  have h := actual_contact (a t-14) 15438142 2045753 48602 1594323 ph base
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rwa [show a t-14+10=a t-4 by unfold a; omega] at h

/-- Six infinite dyadic grade progressions with a free ordinary lower
entry into the already checked integer relay tail. The exact matching
Below(B) is the only payment premise; no all-grade upper arm claim. -/
theorem ready {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%8388608=923436 ∨ t%8388608=1598736 ∨ t%8388608=3525644 ∨ t%8388608=4729868 ∨ t%8388608=5084432 ∨ t%8388608=5317904)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B t)) :
    P (B t) ↔ P 1 := by
  have meet : shortcutStep^[26] (3^(a t-14)-1)=shortcutStep^[26] (3^(a t-4)-1) := by
    rcases phase with h0|h1|h2|h3|h4|h5
    · exact phase_923436 t h0
    · exact phase_1598736 t h1
    · exact phase_3525644 t h2
    · exact phase_4729868 t h3
    · exact phase_5084432 t h4
    · exact phase_5317904 t h5
  have m : P (L t 14) ↔ P (L t 4) := merge inv meet
  have lo : P (B t) ↔ P (L t 4) := sameLabel inv (h:=5) (j:=1) (lower_prepared t)
  exact lo.trans (m.symm.trans (PureIntegerRelayTail.tail inv t 14 (by decide)
    (Or.inr (Or.inl rfl)) below))

#print axioms lower_prepared
#print axioms phase_923436
#print axioms phase_1598736
#print axioms phase_3525644
#print axioms phase_4729868
#print axioms phase_5084432
#print axioms phase_5317904
#print axioms ready

end CollatzConjecture.PureReadyMerger26
