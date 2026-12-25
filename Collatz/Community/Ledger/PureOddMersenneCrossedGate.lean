import Collatz.Community.Ledger.PureIntegerRelayTail

namespace CollatzConjecture.PureOddMersenneCrossedGate
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B L)
open private affine sameLabel power_split from Collatz.Community.Ledger.PureIntegerRelayTail
open private fold_mod expStep resStep from Collatz.Community.Ledger.PureQuarterCrossedGate
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

abbrev W := EvenCoverActualParent.W

private theorem affineMeet (h j a b d e r s z x y : ℕ)
    (hx : x=a+2^h*(d*z)) (hy : y=b+2^j*(e*z))
    (ha : shortcutStep^[h] a=r) (hs : 3^shortcutOddCount h a*d=s)
    (hb : shortcutStep^[j] b=r) (ht : 3^shortcutOddCount j b*e=s) :
    shortcutStep^[h] x=shortcutStep^[j] y := by
  rw [hx,hy,affine h a d r s ha hs z,affine j b e r s hb ht z]

private def Lraw (r m n z : ℕ) := 2^(64-n)*(r+m*z)-1
private def Braw (r m z : ℕ) := 2^64*(r+m*z)-12

/-- Transfer a single pinned ternary phase to the common affine scale. -/
private theorem phase_shape (p r t X I : ℕ)
    (base : (2:ℕ)^(812+66*t) ≡ X [MOD 3^(p+2)])
    (hinv : I*(2:ℕ)^64 ≡ 1 [MOD 3^(p+2)])
    (hr : I*X ≡ r [MOD 3^(p+2)]) (small : r<3^(p+2)) (v : ℕ) :
    ∃ z, B (t+3^p*v)=Braw r (3^(p+2)) z ∧
      ∀ n, n≤64 → L (t+3^p*v) n=Lraw r (3^(p+2)) n z := by
  let k := t+3^p*v
  let w := (2:ℕ)^(a k-64)
  have hw : (2:ℕ)^a k =2^64*w := power_split (by unfold a; omega)
  have h := PureTernaryPhaseLift.phase_progression p X t base v
  change (2:ℕ)^a k ≡ X [MOD 3^(p+2)] at h
  rw [hw] at h
  have hm : w ≡ r [MOD 3^(p+2)] := calc
    _ ≡ (I*2^64)*w [MOD 3^(p+2)] := by
      simpa only [one_mul] using (hinv.mul_right w).symm
    _ = I*(2^64*w) := by ring
    _ ≡ I*X [MOD 3^(p+2)] := h.mul_left I
    _ ≡ r [MOD 3^(p+2)] := hr
  change w%3^(p+2)=r%3^(p+2) at hm
  rw [Nat.mod_eq_of_lt small] at hm
  have e := Nat.mod_add_div w (3^(p+2))
  rw [hm] at e
  refine ⟨w/3^(p+2),?_,?_⟩
  · unfold B Braw
    rw [hw]
    exact congrArg (fun y : ℕ => 2^64*y-12) e.symm
  · intro n hn
    have hpow : (2:ℕ)^(a k-n)=2^(64-n)*w := by
      unfold w
      rw [←pow_add]
      congr 1
      unfold a
      omega
    unfold L Lraw
    rw [hpow]
    exact congrArg (fun y : ℕ => 2^(64-n)*y-1) e.symm


structure Gate (t C H J : ℕ) : Prop where
  pos : 0<C
  unit : C%9=1
  smaller : C<B t
  fee : W C=81000*C
  entry : shortcutStep^[5] (B t)=shortcutStep^[1] (L t 4)
  lo : shortcutStep^[H] C=shortcutStep^[3] (L t 5)
  hi : shortcutStep^[J] (9*C-1)=shortcutStep^[20] (9*B t-1)

/-- The ordinary odd Mersenne bridge needs only shortcut invariance;
    the single strict wallet comparison buys the crossed gate. -/
theorem payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t C H J : ℕ} (g : Gate t C H J)
    (below : TriplingAgreementBelowWith W P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  have cash : W C<W (B t) := by
    have feeB : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
    rw [g.fee,feeB]
    exact Nat.mul_lt_mul_of_pos_left g.smaller (by decide)
  have adj := TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (a t-5) (by unfold a; omega)
  rw [show a t-5+1=a t-4 by unfold a; omega] at adj
  have merge : P (L t 5) ↔ P (L t 4) := adj
  exact (sameLabel inv g.entry).trans (merge.symm.trans
    ((sameLabel inv g.lo).symm.trans ((below _ g.pos g.unit cash).trans (sameLabel inv g.hi))))

private theorem base_s195500 :
    (2:ℕ)^(812+66*195500) ≡ 718834 [MOD 3^(12+2)] := by
  let bits := [true,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,false,false,false,false,true,false,false]
  have h := fold_mod (3^(12+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*195500 := by decide +kernel
  have hr : bits.foldl (resStep (3^(12+2))) 1=718834 := by decide +kernel
  rw [he,hr] at h
  exact h

private def C_s195500 (z : ℕ) := 50034657607377154666582555+87042659012253300578844672*z

private theorem fee_s195500 (z : ℕ) : W (C_s195500 z)=81000*C_s195500 z := by
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s195500
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem entry_s195500 (z : ℕ) :
    shortcutStep^[5] (Braw 2749390 4782969 z)=shortcutStep^[1] (Lraw 2749390 4782969 4 z) := by
  exact affineMeet 5 1 50717293688816304117514228 3169830855551019007344639 2757193907983953136975872 2757193907983953136975872 4754746283326528511016959 8271581723951859410927616 z (Braw 2749390 4782969 z) (Lraw 2749390 4782969 4 z)
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem lo_s195500 (z : ℕ) :
    shortcutStep^[27] (C_s195500 z)=shortcutStep^[3] (Lraw 2749390 4782969 5 z) := by
  exact affineMeet 27 3 50034657607377154666582555 1584915427775509503672319 648518346341351424 344649238497994142121984 5349089568742344574894079 9305529439445841837293568 z (C_s195500 z) (Lraw 2749390 4782969 5 z)
    (by unfold C_s195500; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s195500 (z : ℕ) :
    shortcutStep^[39] ((9*C_s195500 z-1))=shortcutStep^[20] ((9*Braw 2749390 4782969 z-1)) := by
  exact affineMeet 39 20 450311918466394391999242994 456455643199346737057628051 1424967069597696 757285924434069159936 77113864732584644727275503 134150929655722049475182592 z ((9*C_s195500 z-1)) ((9*Braw 2749390 4782969 z-1))
    (by unfold C_s195500; omega) (by unfold Braw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_195500 (v : ℕ) : ∃ C, Gate (195500+531441*v) C 27 39 := by
  obtain ⟨z,hB,hL⟩ := phase_shape 12 2749390 195500 718834 270121 base_s195500
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  change B (195500+531441*v)=Braw 2749390 4782969 z at hB
  have h4 := hL 4 (by decide)
  have h5 := hL 5 (by decide)
  change L (195500+531441*v) 4=Lraw 2749390 4782969 4 z at h4
  change L (195500+531441*v) 5=Lraw 2749390 4782969 5 z at h5
  refine ⟨C_s195500 z,⟨by unfold C_s195500; omega,by unfold C_s195500; omega,?_,fee_s195500 z,?_,?_,?_⟩⟩
  · rw [hB]; unfold C_s195500 Braw; omega
  · rw [hB,h4]; exact entry_s195500 z
  · rw [h5]; exact lo_s195500 z
  · rw [hB]; exact hi_s195500 z

private theorem base_s395867 :
    (2:ℕ)^(812+66*395867) ≡ 417271 [MOD 3^(12+2)] := by
  let bits := [true,true,false,false,false,true,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,false,false,true,false]
  have h := fold_mod (3^(12+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*395867 := by decide +kernel
  have hr : bits.foldl (resStep (3^(12+2))) 1=417271 := by decide +kernel
  rw [he,hr] at h
  exact h

private def C_s395867 (z : ℕ) := 54509949530376714702440443+87042659012253300578844672*z

private theorem fee_s395867 (z : ℕ) : W (C_s395867 z)=81000*C_s395867 z := by
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s395867
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem entry_s395867 (z : ℕ) :
    shortcutStep^[5] (Braw 2995306 4782969 z)=shortcutStep^[1] (Lraw 2995306 4782969 4 z) := by
  exact affineMeet 5 1 55253643204446662212714484 3453352700277916388294655 2757193907983953136975872 2757193907983953136975872 5180029050416874582441983 8271581723951859410927616 z (Braw 2995306 4782969 z) (Lraw 2995306 4782969 4 z)
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem lo_s395867 (z : ℕ) :
    shortcutStep^[27] (C_s395867 z)=shortcutStep^[3] (Lraw 2995306 4782969 5 z) := by
  exact affineMeet 27 3 54509949530376714702440443 1726676350138958194147327 648518346341351424 344649238497994142121984 5827532681718983905247231 9305529439445841837293568 z (C_s395867 z) (Lraw 2995306 4782969 5 z)
    (by unfold C_s395867; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s395867 (z : ℕ) :
    shortcutStep^[39] ((9*C_s395867 z-1))=shortcutStep^[20] ((9*Braw 2995306 4782969 z-1)) := by
  exact affineMeet 39 20 490589545773390432321963986 497282788840019959914430355 1424967069597696 757285924434069159936 84011224932330146635972591 134150929655722049475182592 z ((9*C_s395867 z-1)) ((9*Braw 2995306 4782969 z-1))
    (by unfold C_s395867; omega) (by unfold Braw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_395867 (v : ℕ) : ∃ C, Gate (395867+531441*v) C 27 39 := by
  obtain ⟨z,hB,hL⟩ := phase_shape 12 2995306 395867 417271 270121 base_s395867
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  change B (395867+531441*v)=Braw 2995306 4782969 z at hB
  have h4 := hL 4 (by decide)
  have h5 := hL 5 (by decide)
  change L (395867+531441*v) 4=Lraw 2995306 4782969 4 z at h4
  change L (395867+531441*v) 5=Lraw 2995306 4782969 5 z at h5
  refine ⟨C_s395867 z,⟨by unfold C_s395867; omega,by unfold C_s395867; omega,?_,fee_s395867 z,?_,?_,?_⟩⟩
  · rw [hB]; unfold C_s395867 Braw; omega
  · rw [hB,h4]; exact entry_s395867 z
  · rw [h5]; exact lo_s395867 z
  · rw [hB]; exact hi_s395867 z

private theorem base_s183188 :
    (2:ℕ)^(812+66*183188) ≡ 36451498 [MOD 3^(14+2)] := by
  let bits := [true,false,true,true,true,false,false,false,false,true,true,true,true,true,true,true,false,true,false,true,false,true,false,false]
  have h := fold_mod (3^(14+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*183188 := by decide +kernel
  have hr : bits.foldl (resStep (3^(14+2))) 1=36451498 := by decide +kernel
  rw [he,hr] at h
  exact h

private def C_s183188 (z : ℕ) := 532677122933194587875295259+696341272098026404630757376*z

private theorem fee_s183188 (z : ℕ) : W (C_s183188 z)=81000*C_s183188 z := by
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s183188
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem entry_s183188 (z : ℕ) :
    shortcutStep^[5] (Braw 32929261 43046721 z)=shortcutStep^[1] (Lraw 32929261 43046721 4 z) := by
  exact affineMeet 5 1 607437650203385063356235764 37964853137711566459764735 24814745171855578232782848 24814745171855578232782848 56947279706567349689647103 74444235515566734698348544 z (Braw 32929261 43046721 z) (Lraw 32929261 43046721 4 z)
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem lo_s183188 (z : ℕ) :
    shortcutStep^[30] (C_s183188 z)=shortcutStep^[3] (Lraw 32929261 43046721 5 z) := by
  exact affineMeet 30 3 532677122933194587875295259 18982426568855783229882367 648518346341351424 3101843146481947279097856 64065689669888268400852991 83749764955012576535642112 z (C_s183188 z) (Lraw 32929261 43046721 5 z)
    (by unfold C_s183188; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s183188 (z : ℕ) :
    shortcutStep^[42] ((9*C_s183188 z-1))=shortcutStep^[20] ((9*Braw 32929261 43046721 z-1)) := by
  exact affineMeet 42 20 4794094106398751290877657330 5466938851830465570206121875 1424967069597696 6815573319906622439424 923587624345027431836418031 1207358366901498445276643328 z ((9*C_s183188 z-1)) ((9*Braw 32929261 43046721 z-1))
    (by unfold C_s183188; omega) (by unfold Braw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_183188 (v : ℕ) : ∃ C, Gate (183188+4782969*v) C 30 42 := by
  obtain ⟨z,hB,hL⟩ := phase_shape 14 32929261 183188 36451498 24184966 base_s183188
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  change B (183188+4782969*v)=Braw 32929261 43046721 z at hB
  have h4 := hL 4 (by decide)
  have h5 := hL 5 (by decide)
  change L (183188+4782969*v) 4=Lraw 32929261 43046721 4 z at h4
  change L (183188+4782969*v) 5=Lraw 32929261 43046721 5 z at h5
  refine ⟨C_s183188 z,⟨by unfold C_s183188; omega,by unfold C_s183188; omega,?_,fee_s183188 z,?_,?_,?_⟩⟩
  · rw [hB]; unfold C_s183188 Braw; omega
  · rw [hB,h4]; exact entry_s183188 z
  · rw [h5]; exact lo_s183188 z
  · rw [hB]; exact hi_s183188 z

private theorem base_s448355 :
    (2:ℕ)^(812+66*448355) ≡ 35374279 [MOD 3^(14+2)] := by
  let bits := [true,true,true,false,false,false,false,true,true,true,false,false,false,true,false,true,false,true,false,true,true,false,false,true,false]
  have h := fold_mod (3^(14+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*448355 := by decide +kernel
  have hr : bits.foldl (resStep (3^(14+2))) 1=35374279 := by decide +kernel
  rw [he,hr] at h
  exact h

private def C_s448355 (z : ℕ) := 100989324089266890784462363+696341272098026404630757376*z

private theorem fee_s448355 (z : ℕ) : W (C_s448355 z)=81000*C_s448355 z := by
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s448355
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem entry_s448355 (z : ℕ) :
    shortcutStep^[5] (Braw 6243001 43046721 z)=shortcutStep^[1] (Lraw 6243001 43046721 4 z) := by
  exact affineMeet 5 1 115163041698912804448239604 7197690106182050278014975 24814745171855578232782848 24814745171855578232782848 10796535159273075417022463 74444235515566734698348544 z (Braw 6243001 43046721 z) (Lraw 6243001 43046721 4 z)
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem lo_s448355 (z : ℕ) :
    shortcutStep^[30] (C_s448355 z)=shortcutStep^[3] (Lraw 6243001 43046721 5 z) := by
  exact affineMeet 30 3 100989324089266890784462363 3598845053091025139007487 648518346341351424 3101843146481947279097856 12146102054182209844150271 83749764955012576535642112 z (C_s448355 z) (Lraw 6243001 43046721 5 z)
    (by unfold C_s448355; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s448355 (z : ℕ) :
    shortcutStep^[42] ((9*C_s448355 z-1))=shortcutStep^[20] ((9*Braw 6243001 43046721 z-1)) := by
  exact affineMeet 42 20 908903916803402017060161266 1036467375290215240034156435 1424967069597696 6815573319906622439424 175101362352882155538874351 1207358366901498445276643328 z ((9*C_s448355 z-1)) ((9*Braw 6243001 43046721 z-1))
    (by unfold C_s448355; omega) (by unfold Braw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_448355 (v : ℕ) : ∃ C, Gate (448355+4782969*v) C 30 42 := by
  obtain ⟨z,hB,hL⟩ := phase_shape 14 6243001 448355 35374279 24184966 base_s448355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) v
  change B (448355+4782969*v)=Braw 6243001 43046721 z at hB
  have h4 := hL 4 (by decide)
  have h5 := hL 5 (by decide)
  change L (448355+4782969*v) 4=Lraw 6243001 43046721 4 z at h4
  change L (448355+4782969*v) 5=Lraw 6243001 43046721 5 z at h5
  refine ⟨C_s448355 z,⟨by unfold C_s448355; omega,by unfold C_s448355; omega,?_,fee_s448355 z,?_,?_,?_⟩⟩
  · rw [hB]; unfold C_s448355 Braw; omega
  · rw [hB,h4]; exact entry_s448355 z
  · rw [h5]; exact lo_s448355 z
  · rw [hB]; exact hi_s448355 z

#print axioms payment
#print axioms phase_195500
#print axioms phase_395867
#print axioms phase_183188
#print axioms phase_448355
end CollatzConjecture.PureOddMersenneCrossedGate
