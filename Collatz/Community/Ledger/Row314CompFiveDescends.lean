import Collatz.Community.Ledger.Row314SmallerTransfers

/-! Row 314 companion five (h ≡ 7 mod 8): new `Descends` sources from note n-d1a272ab86 §1.
Each caller `82+288*(h0+hmod*s)` meets a smaller live row-314 helper `c0+cs*s` on both arms.
Leaf 51839 mod 65536 is left out: its helper meets the H1 cut c ≡ 65170 mod 147456. -/

namespace CollatzConjecture.Row314CompFiveDescends

open Row314SmallerTransfers
open private donorLive fromJoins from Collatz.Community.Ledger.Row314SmallerTransfers
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left,right,head,rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- Uniform pattern: for every h ≡ 4127 mod 8192 the helper c = 105778+209952*s works. -/
theorem uniform4127 (s : ℕ) :
    shortcutStep^[17] (82+288*(4127+8192*s)) = shortcutStep^[4] (105778+209952*s) ∧
    shortcutStep^[13] (9*(82+288*(4127+8192*s))-1) = 9*(105778+209952*s)-1 ∧
    105778+209952*s < 82+288*(4127+8192*s) ∧ (105778+209952*s) % 288 = 82 := by
  let a : TriplingLowerAffineForm := ⟨1188658,2359296⟩
  let c : TriplingLowerAffineForm := ⟨105778,209952⟩
  have ea : 82+288*(4127+8192*s) = a.value s := by
    dsimp [a,TriplingLowerAffineForm.value]; omega
  have ec : 105778+209952*s = c.value s := rfl
  refine ⟨?_,?_,by omega,by omega⟩
  · rw [ea, ec]; exact joinEq (i:=17) (j:=4) (by decide +kernel) s
  · rw [ea, ec, ← upper_value (a:=a) (by decide) s, ← upper_value (a:=c) (by decide) s]
    exact joinEq (i:=13) (j:=0) (by decide +kernel) s

theorem source_2687 (s : ℕ) : Descends (82+288*(2687+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨773938,18874368⟩
  let c : TriplingLowerAffineForm := ⟨30610,746496⟩
  have live := donorLive (106+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(106+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(2687+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=19) (l:=8) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_6783 (s : ℕ) : Descends (82+288*(6783+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨1953586,18874368⟩
  let c : TriplingLowerAffineForm := ⟨77266,746496⟩
  have live := donorLive (268+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(268+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(6783+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=20) (l:=9) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_19071 (s : ℕ) : Descends (82+288*(19071+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨5492530,18874368⟩
  let c : TriplingLowerAffineForm := ⟨217234,746496⟩
  have live := donorLive (754+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(754+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(19071+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=19) (l:=8) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_25215 (s : ℕ) : Descends (82+288*(25215+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨7262002,18874368⟩
  let c : TriplingLowerAffineForm := ⟨287218,746496⟩
  have live := donorLive (997+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(997+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(25215+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=21) (l:=10) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_31359 (s : ℕ) : Descends (82+288*(31359+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨9031474,18874368⟩
  let c : TriplingLowerAffineForm := ⟨357202,746496⟩
  have live := donorLive (1240+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(1240+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(31359+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=21) (l:=10) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_35455 (s : ℕ) : Descends (82+288*(35455+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨10211122,18874368⟩
  let c : TriplingLowerAffineForm := ⟨403858,746496⟩
  have live := donorLive (1402+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(1402+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(35455+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=19) (l:=8) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_39551 (s : ℕ) : Descends (82+288*(39551+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨11390770,18874368⟩
  let c : TriplingLowerAffineForm := ⟨450514,746496⟩
  have live := donorLive (1564+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(1564+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(39551+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=20) (l:=9) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_34247 (s : ℕ) : Descends (82+288*(34247+131072*s)) := by
  let a : TriplingLowerAffineForm := ⟨9863218,37748736⟩
  let c : TriplingLowerAffineForm := ⟨1755442,6718464⟩
  have live := donorLive (6095+23328*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(6095+23328*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(34247+131072*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=12) (j:=0) (k:=22) (l:=10) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_4127 (s : ℕ) : Descends (82+288*(4127+262144*s)) := by
  let a : TriplingLowerAffineForm := ⟨1188658,75497472⟩
  let c : TriplingLowerAffineForm := ⟨105778,6718464⟩
  have live := donorLive (367+23328*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(367+23328*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(4127+262144*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=17) (j:=4) (k:=13) (l:=0) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_69663 (s : ℕ) : Descends (82+288*(69663+262144*s)) := by
  let a : TriplingLowerAffineForm := ⟨20063026,75497472⟩
  let c : TriplingLowerAffineForm := ⟨1785394,6718464⟩
  have live := donorLive (6199+23328*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(6199+23328*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(69663+262144*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=17) (j:=4) (k:=13) (l:=0) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_108055 (s : ℕ) : Descends (82+288*(108055+262144*s)) := by
  let a : TriplingLowerAffineForm := ⟨31119922,75497472⟩
  let c : TriplingLowerAffineForm := ⟨8308018,20155392⟩
  have live := donorLive (28847+69984*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(28847+69984*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(108055+262144*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=13) (j:=0) (k:=23) (l:=10) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_135199 (s : ℕ) : Descends (82+288*(135199+262144*s)) := by
  let a : TriplingLowerAffineForm := ⟨38937394,75497472⟩
  let c : TriplingLowerAffineForm := ⟨3465010,6718464⟩
  have live := donorLive (12031+23328*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(12031+23328*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(135199+262144*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=17) (j:=4) (k:=13) (l:=0) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

theorem source_198087 (s : ℕ) : Descends (82+288*(198087+262144*s)) := by
  let a : TriplingLowerAffineForm := ⟨57049138,75497472⟩
  let c : TriplingLowerAffineForm := ⟨10153522,13436928⟩
  have live := donorLive (35255+46656*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(35255+46656*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(198087+262144*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=12) (j:=0) (k:=23) (l:=11) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

#print axioms uniform4127
#print axioms source_2687
#print axioms source_6783
#print axioms source_19071
#print axioms source_25215
#print axioms source_31359
#print axioms source_35455
#print axioms source_39551
#print axioms source_34247
#print axioms source_4127
#print axioms source_69663
#print axioms source_108055
#print axioms source_135199
#print axioms source_198087
end CollatzConjecture.Row314CompFiveDescends
