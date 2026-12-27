import Collatz.Community.Ledger.UniversalIntegerRelay

namespace CollatzConjecture.PureFractionalSeedRelays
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

private theorem price303high (x : ℕ) (row : x%144=91)
    (phase : (x/144)%8=5) (lo : ¬2^23 ∣ 3*x-1) : W x=122000*x := by
  have bot : Bottom x := Or.inr (Or.inl row)
  have ext : ThreeExtendedSkipRank.W x=122*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,d⟩|⟨bad,_⟩)
      · exact off bot
      · omega
      · exact lo d
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]
    have ix : x=91+144*(x/144) := by omega
    have pr := residueRank_303 (x/144)
    rw [ite_eq_left phase, ←ix] at pr
    exact pr
  unfold W EvenCoverActualParent.W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega)]
  split <;> rw [ext] <;> ring

private theorem price314low (x : ℕ) (row : x%288=82)
    (phase : (x/288)%4≠3) (lo : ¬2^22 ∣ 46+162*(x/288))
    (nospecial : ¬(4 ∣ 46+162*(x/288) ∧ ¬8 ∣ 46+162*(x/288))) :
    W x=243000*x := by
  have bot : Bottom x := Or.inr (Or.inr row)
  have ext : ThreeExtendedSkipRank.W x=243*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,d⟩)
      · exact off bot
      · omega
      · omega
      · exact lo d),ite_eq_right (by rintro ⟨_,bad,nd⟩; exact nospecial ⟨bad,nd⟩)]
    have ix : x=82+288*(x/288) := by omega
    have pr := residueRank_314 (x/288)
    rw [ite_eq_right phase, ←ix] at pr
    exact pr
  unfold W EvenCoverActualParent.W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega)]
  split <;> rw [ext] <;> ring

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

/-- An exact first donor is enough for the full lower receipt; the
arm reaching the cheaper tail is already paid below that very donor. -/
structure Packet (t C : ℕ) (crossed : Bool) (num den : ℕ) : Prop where
  pos : 0<C
  unit : C%9=1
  firstFee : W C=81000*C
  smaller : W C<W (B t)
  cap : den*W C<num*W (B t)
  paid : ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ X, TriplingAgreementBelowWith W P X → W C<W X → (P (B t) ↔ P 1)
  ready : ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith W P C → (P (if crossed then C else 9*C-1) ↔ P 1)

private theorem base_s1512 :
    (2:ℕ)^(812+66*1512) ≡ 32809 [MOD 3^(8+2)] := by
  let bits := [true,true,false,false,false,true,false,false,false,true,true,true,true,true,true,false,false]
  have h := fold_mod (3^(8+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*1512 := by decide +kernel
  have hr : bits.foldl (resStep (3^(8+2))) 1=32809 := by decide +kernel
  rw [he,hr] at h
  exact h

private theorem entry_s1512 (z : ℕ) :
    shortcutStep^[5] (Braw 30724 59049 z)=shortcutStep^[1] (Lraw 30724 59049 4 z) := by
  exact affineMeet 5 1 566757764920652263849972 35422360307540766490623 34039430962764853542912 34039430962764853542912 53133540461311149735935 102118292888294560628736 z _ _
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1512_0 (z : ℕ) := 265368061855851814440955+510015580149921683079168*z
private theorem fee_s1512_0 (z : ℕ) :
    0<C_s1512_0 z ∧ C_s1512_0 z%9=1 ∧ W (C_s1512_0 z)=81000*C_s1512_0 z := by
  refine ⟨by unfold C_s1512_0; omega,by unfold C_s1512_0; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s1512_0
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s1512_0 (z : ℕ) :
    shortcutStep^[15] (C_s1512_0 z)=shortcutStep^[1] (Lraw 30724 59049 4 z) := by
  exact affineMeet 15 1 265368061855851814440955 35422360307540766490623 15564440312192434176 34039430962764853542912 53133540461311149735935 102118292888294560628736 z _ _
    (by unfold C_s1512_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1512_0 (z : ℕ) :
    shortcutStep^[28] (9*C_s1512_0 z-1)=shortcutStep^[9] (Lraw 30724 59049 9 z) := by
  exact affineMeet 28 9 2388312556702666329968594 1106948759610648952831 17099604835172352 4155203974946881536 42554828975422662770687 81786879838879469273088 z _ _
    (by unfold C_s1512_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1512_1 (z : ℕ) := 88456020618617271480178+170005193383307227693056*z
private theorem fee_s1512_1 (z : ℕ) :
    0<C_s1512_1 z ∧ C_s1512_1 z%9=1 ∧ W (C_s1512_1 z)=243000*C_s1512_1 z := by
  refine ⟨by unfold C_s1512_1; omega,by unfold C_s1512_1; omega,?_⟩
  apply price314low
  · unfold C_s1512_1; omega
  · unfold C_s1512_1; omega
  · unfold C_s1512_1
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  · unfold C_s1512_1
    rintro ⟨_,bad⟩
    apply bad
    refine ⟨(46+162*((88456020618617271480178+170005193383307227693056*z)/288))/8,?_⟩
    omega

private theorem lo_s1512_1 (z : ℕ) :
    shortcutStep^[19] (C_s1512_1 z)=shortcutStep^[0] (Lraw 30724 59049 9 z) := by
  exact affineMeet 19 0 88456020618617271480178 1106948759610648952831 324259173170675712 2127464435172803346432 1106948759610648952831 2127464435172803346432 z _ _
    (by unfold C_s1512_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1512_1 (z : ℕ) :
    shortcutStep^[34] (9*C_s1512_1 z-1)=shortcutStep^[9] (Lraw 30724 59049 15 z) := by
  exact affineMeet 34 9 796104185567555443321601 17296074368916389887 89060441849856 64925062108545024 664919202740979105791 1277919997482491707392 z _ _
    (by unfold C_s1512_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Published seed path on t=1512 mod 6561, now with exact
first-donor wallet and a ready arm at its own matching Below. -/
theorem phase_1512 (v : ℕ) : ∃ C, Packet (1512+6561*v) C false 1 2 := by
  let t := 1512+6561*v
  obtain ⟨z,hB,hL⟩ := phase_shape 8 30724 1512 32809 33925 base_s1512
    (by decide +kernel) (by decide +kernel) (by decide) v
  have hB' : B t=Braw 30724 59049 z := hB
  have hL' : ∀ n, n≤64 → L t n=Lraw 30724 59049 n z := hL
  have parentFee : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  obtain ⟨pos0,unit0,fee0⟩ := fee_s1512_0 z
  have small : W (C_s1512_0 z)<W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s1512_0 Braw
    omega
  have cap : 2*W (C_s1512_0 z)<1*W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s1512_0 Braw
    omega
  have headroom : 3*W (B t)≤32*W (C_s1512_0 z) := by
    rw [fee0,parentFee,hB']
    unfold C_s1512_0 Braw
    omega
  obtain ⟨pos1,unit1,fee1⟩ := fee_s1512_1 z
  have smaller1 : W (C_s1512_1 z)<W (C_s1512_0 z) := by
    rw [fee1,fee0]
    unfold C_s1512_1 C_s1512_0
    omega
  have exit (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
      (X : ℕ) (below : TriplingAgreementBelowWith W P X) (room : W (C_s1512_0 z)≤W X) :
      P (Lraw 30724 59049 9 z) ↔ P 1 := by
    have q1 := (sameLabel inv (lo_s1512_1 z)).symm.trans ((below _ pos1 unit1 (smaller1.trans_le room)).trans (sameLabel inv (hi_s1512_1 z)))
    have tail : P (L t 15) ↔ P 1 :=
      UniversalIntegerRelay.pure_wallet inv below t 15 (by decide) (by unfold t a; omega)
        (headroom.trans (Nat.mul_le_mul_left 32 room))
    rw [hL' 15 (by decide)] at tail
    exact q1.trans (tail)
  refine ⟨C_s1512_0 z,pos0,unit0,fee0,small,cap,?_,?_⟩
  · intro P inv X below paid
    have entry := sameLabel inv (entry_s1512 z)
    rw [←hB'] at entry
    have q := (sameLabel inv (lo_s1512_0 z)).symm.trans ((below _ pos0 unit0 paid).trans (sameLabel inv (hi_s1512_0 z)))
    exact entry.trans (q.trans (exit P inv X below paid.le))
  · intro P inv below
    exact (sameLabel inv (hi_s1512_0 z)).trans (exit P inv _ below le_rfl)

#print axioms phase_1512

private theorem base_s1590 :
    (2:ℕ)^(812+66*1590) ≡ 16717 [MOD 3^(7+2)] := by
  let bits := [true,true,false,false,true,true,true,false,true,false,false,false,true,true,false,false,false]
  have h := fold_mod (3^(7+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*1590 := by decide +kernel
  have hr : bits.foldl (resStep (3^(7+2))) 1=16717 := by decide +kernel
  rw [he,hr] at h
  exact h

private theorem entry_s1590 (z : ℕ) :
    shortcutStep^[5] (Braw 17629 19683 z)=shortcutStep^[1] (Lraw 17629 19683 4 z) := by
  exact affineMeet 5 1 325197651275425685438452 20324853204714105339903 11346476987588284514304 11346476987588284514304 30487279807071158009855 34039430962764853542912 z _ _
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1590_0 (z : ℕ) := 304528939100170006299931+340010386766614455386112*z
private theorem fee_s1590_0 (z : ℕ) :
    0<C_s1590_0 z ∧ C_s1590_0 z%9=1 ∧ W (C_s1590_0 z)=81000*C_s1590_0 z := by
  refine ⟨by unfold C_s1590_0; omega,by unfold C_s1590_0; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s1590_0
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s1590_0 (z : ℕ) :
    shortcutStep^[35] (C_s1590_0 z)=shortcutStep^[13] (Lraw 17629 19683 11 z) := by
  exact affineMeet 35 13 304528939100170006299931 158787915661828947967 9895604649984 21641687369515008 30903225837611586158591 34503839932027276099584 z _ _
    (by unfold C_s1590_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1590_0 (z : ℕ) :
    shortcutStep^[16] (9*C_s1590_0 z-1)=shortcutStep^[1] (Lraw 17629 19683 4 z) := by
  exact affineMeet 16 1 2740760451901530056699378 20324853204714105339903 46693320936577302528 11346476987588284514304 30487279807071158009855 34039430962764853542912 z _ _
    (by unfold C_s1590_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1590_1 (z : ℕ) := 42824382060961407135691+47813960639055157788672*z
private theorem fee_s1590_1 (z : ℕ) :
    0<C_s1590_1 z ∧ C_s1590_1 z%9=1 ∧ W (C_s1590_1 z)=81000*C_s1590_1 z := by
  refine ⟨by unfold C_s1590_1; omega,by unfold C_s1590_1; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s1590_1
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s1590_1 (z : ℕ) :
    shortcutStep^[17] (C_s1590_1 z)=shortcutStep^[1] (Lraw 17629 19683 11 z) := by
  exact affineMeet 17 1 42824382060961407135691 158787915661828947967 364791569817010176 88644351465533472768 238181873492743421951 265933054396600418304 z _ _
    (by unfold C_s1590_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1590_1 (z : ℕ) :
    shortcutStep^[30] (9*C_s1590_1 z-1)=shortcutStep^[9] (Lraw 17629 19683 16 z) := by
  exact affineMeet 30 9 385419438548652664221218 4962122364432154623 400771988324352 10820843684757504 190760653318590038015 212986666247081951232 z _ _
    (by unfold C_s1590_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1590_2 (z : ℕ) := 1505544681830674469419+1680959553716782891008*z
private theorem fee_s1590_2 (z : ℕ) :
    0<C_s1590_2 z ∧ C_s1590_2 z%9=1 ∧ W (C_s1590_2 z)=122000*C_s1590_2 z := by
  refine ⟨by unfold C_s1590_2; omega,by unfold C_s1590_2; omega,?_⟩
  apply price303high
  · unfold C_s1590_2; omega
  · unfold C_s1590_2; omega
  · unfold C_s1590_2
    rintro ⟨q,hq⟩
    norm_num at hq
    omega

private theorem lo_s1590_2 (z : ℕ) :
    shortcutStep^[14] (C_s1590_2 z)=shortcutStep^[1] (Lraw 17629 19683 16 z) := by
  exact affineMeet 14 1 1505544681830674469419 4962122364432154623 102597629011034112 2770135983297921024 7443183546648231935 8310407949893763072 z _ _
    (by unfold C_s1590_2; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1590_2 (z : ℕ) :
    shortcutStep^[33] (9*C_s1590_2 z-1)=shortcutStep^[13] (Lraw 17629 19683 23 z) := by
  exact affineMeet 33 13 13549902136476070224770 38766580972126207 1761205026816 5283615080448 7544732870510641151 8423789045905096704 z _ _
    (by unfold C_s1590_2; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Published seed path on t=1590 mod 2187, now with exact
first-donor wallet and a ready arm at its own matching Below. -/
theorem phase_1590 (v : ℕ) : ∃ C, Packet (1590+2187*v) C true 15 16 := by
  let t := 1590+2187*v
  obtain ⟨z,hB,hL⟩ := phase_shape 7 17629 1590 16717 14242 base_s1590
    (by decide +kernel) (by decide +kernel) (by decide) v
  have hB' : B t=Braw 17629 19683 z := hB
  have hL' : ∀ n, n≤64 → L t n=Lraw 17629 19683 n z := hL
  have parentFee : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  obtain ⟨pos0,unit0,fee0⟩ := fee_s1590_0 z
  have small : W (C_s1590_0 z)<W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s1590_0 Braw
    omega
  have cap : 16*W (C_s1590_0 z)<15*W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s1590_0 Braw
    omega
  have headroom : 3*W (B t)≤32*W (C_s1590_0 z) := by
    rw [fee0,parentFee,hB']
    unfold C_s1590_0 Braw
    omega
  obtain ⟨pos1,unit1,fee1⟩ := fee_s1590_1 z
  have smaller1 : W (C_s1590_1 z)<W (C_s1590_0 z) := by
    rw [fee1,fee0]
    unfold C_s1590_1 C_s1590_0
    omega
  obtain ⟨pos2,unit2,fee2⟩ := fee_s1590_2 z
  have smaller2 : W (C_s1590_2 z)<W (C_s1590_0 z) := by
    rw [fee2,fee0]
    unfold C_s1590_2 C_s1590_0
    omega
  have exit (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
      (X : ℕ) (below : TriplingAgreementBelowWith W P X) (room : W (C_s1590_0 z)≤W X) :
      P (Lraw 17629 19683 11 z) ↔ P 1 := by
    have q1 := (sameLabel inv (lo_s1590_1 z)).symm.trans ((below _ pos1 unit1 (smaller1.trans_le room)).trans (sameLabel inv (hi_s1590_1 z)))
    have q2 := (sameLabel inv (lo_s1590_2 z)).symm.trans ((below _ pos2 unit2 (smaller2.trans_le room)).trans (sameLabel inv (hi_s1590_2 z)))
    have tail : P (L t 23) ↔ P 1 :=
      UniversalIntegerRelay.pure_wallet inv below t 23 (by decide) (by unfold t a; omega)
        (headroom.trans (Nat.mul_le_mul_left 32 room))
    rw [hL' 23 (by decide)] at tail
    exact q1.trans (q2.trans (tail))
  refine ⟨C_s1590_0 z,pos0,unit0,fee0,small,cap,?_,?_⟩
  · intro P inv X below paid
    have entry := sameLabel inv (entry_s1590 z)
    rw [←hB'] at entry
    have q := ((sameLabel inv (lo_s1590_0 z)).symm.trans ((below _ pos0 unit0 paid).trans (sameLabel inv (hi_s1590_0 z)))).symm
    exact entry.trans (q.trans (exit P inv X below paid.le))
  · intro P inv below
    exact (sameLabel inv (lo_s1590_0 z)).trans (exit P inv _ below le_rfl)

#print axioms phase_1590

private theorem base_s4356 :
    (2:ℕ)^(812+66*4356) ≡ 22765 [MOD 3^(8+2)] := by
  let bits := [true,false,false,false,true,true,false,false,true,true,false,false,false,true,true,false,true,false,false]
  have h := fold_mod (3^(8+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*4356 := by decide +kernel
  have hr : bits.foldl (resStep (3^(8+2))) 1=22765 := by decide +kernel
  rw [he,hr] at h
  exact h

private theorem entry_s4356 (z : ℕ) :
    shortcutStep^[5] (Braw 754 59049 z)=shortcutStep^[1] (Lraw 754 59049 4 z) := by
  exact affineMeet 5 1 13908845031577001918452 869302814473562619903 34039430962764853542912 34039430962764853542912 1303954221710343929855 102118292888294560628736 z _ _
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s4356_0 (z : ℕ) := 8683223479551806105467+680020773533228910772224*z
private theorem fee_s4356_0 (z : ℕ) :
    0<C_s4356_0 z ∧ C_s4356_0 z%9=1 ∧ W (C_s4356_0 z)=81000*C_s4356_0 z := by
  refine ⟨by unfold C_s4356_0; omega,by unfold C_s4356_0; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s4356_0
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s4356_0 (z : ℕ) :
    shortcutStep^[17] (C_s4356_0 z)=shortcutStep^[1] (Lraw 754 59049 4 z) := by
  exact affineMeet 17 1 8683223479551806105467 869302814473562619903 5188146770730811392 34039430962764853542912 1303954221710343929855 102118292888294560628736 z _ _
    (by unfold C_s4356_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s4356_0 (z : ℕ) :
    shortcutStep^[30] (9*C_s4356_0 z-1)=shortcutStep^[9] (Lraw 754 59049 9 z) := by
  exact affineMeet 30 9 78149011315966254949202 27165712952298831871 5699868278390784 4155203974946881536 1044341265703316226047 81786879838879469273088 z _ _
    (by unfold C_s4356_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s4356_1 (z : ℕ) := 4121139268615407975739+322744234313622315073536*z
private theorem fee_s4356_1 (z : ℕ) :
    0<C_s4356_1 z ∧ C_s4356_1 z%9=1 ∧ W (C_s4356_1 z)=81000*C_s4356_1 z := by
  refine ⟨by unfold C_s4356_1; omega,by unfold C_s4356_1; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s4356_1
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s4356_1 (z : ℕ) :
    shortcutStep^[13] (C_s4356_1 z)=shortcutStep^[1] (Lraw 754 59049 9 z) := by
  exact affineMeet 13 1 4121139268615407975739 27165712952298831871 39397489540237099008 1063732217586401673216 40748569428448247807 3191196652759205019648 z _ _
    (by unfold C_s4356_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s4356_1 (z : ℕ) :
    shortcutStep^[32] (9*C_s4356_1 z-1)=shortcutStep^[13] (Lraw 754 59049 16 z) := by
  exact affineMeet 32 13 37090253417538671781650 212232132439834623 676302730297344 2028908190892032 41304512950179987455 3234734993627557134336 z _ _
    (by unfold C_s4356_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s4356_2 (z : ℕ) := 96589201608173624338+7564317991725523009536*z
private theorem fee_s4356_2 (z : ℕ) :
    0<C_s4356_2 z ∧ C_s4356_2 z%9=1 ∧ W (C_s4356_2 z)=243000*C_s4356_2 z := by
  refine ⟨by unfold C_s4356_2; omega,by unfold C_s4356_2; omega,?_⟩
  apply price314low
  · unfold C_s4356_2; omega
  · unfold C_s4356_2; omega
  · unfold C_s4356_2
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  · unfold C_s4356_2
    rintro ⟨⟨q,hq⟩,_⟩
    omega

private theorem lo_s4356_2 (z : ℕ) :
    shortcutStep^[16] (C_s4356_2 z)=shortcutStep^[4] (Lraw 754 59049 16 z) := by
  exact affineMeet 16 4 96589201608173624338 212232132439834623 115422332637413376 1038800993736720384 1074425170476662783 84142880492674351104 z _ _
    (by unfold C_s4356_2; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s4356_2 (z : ℕ) :
    shortcutStep^[43] (9*C_s4356_2 z-1)=shortcutStep^[21] (Lraw 754 59049 26 z) := by
  exact affineMeet 43 21 869302814473562619041 207257941835775 7739670528 7739670528 1033778798927806463 80959687397729501184 z _ _
    (by unfold C_s4356_2; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Published seed path on t=4356 mod 6561, now with exact
first-donor wallet and a ready arm at its own matching Below. -/
theorem phase_4356 (v : ℕ) : ∃ C, Packet (4356+6561*v) C false 5 8 := by
  let t := 4356+6561*v
  obtain ⟨z,hB,hL⟩ := phase_shape 8 754 4356 22765 33925 base_s4356
    (by decide +kernel) (by decide +kernel) (by decide) v
  have hB' : B t=Braw 754 59049 z := hB
  have hL' : ∀ n, n≤64 → L t n=Lraw 754 59049 n z := hL
  have parentFee : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  obtain ⟨pos0,unit0,fee0⟩ := fee_s4356_0 z
  have small : W (C_s4356_0 z)<W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s4356_0 Braw
    omega
  have cap : 8*W (C_s4356_0 z)<5*W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s4356_0 Braw
    omega
  have headroom : 3*W (B t)≤32*W (C_s4356_0 z) := by
    rw [fee0,parentFee,hB']
    unfold C_s4356_0 Braw
    omega
  obtain ⟨pos1,unit1,fee1⟩ := fee_s4356_1 z
  have smaller1 : W (C_s4356_1 z)<W (C_s4356_0 z) := by
    rw [fee1,fee0]
    unfold C_s4356_1 C_s4356_0
    omega
  obtain ⟨pos2,unit2,fee2⟩ := fee_s4356_2 z
  have smaller2 : W (C_s4356_2 z)<W (C_s4356_0 z) := by
    rw [fee2,fee0]
    unfold C_s4356_2 C_s4356_0
    omega
  have exit (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
      (X : ℕ) (below : TriplingAgreementBelowWith W P X) (room : W (C_s4356_0 z)≤W X) :
      P (Lraw 754 59049 9 z) ↔ P 1 := by
    have q1 := (sameLabel inv (lo_s4356_1 z)).symm.trans ((below _ pos1 unit1 (smaller1.trans_le room)).trans (sameLabel inv (hi_s4356_1 z)))
    have q2 := (sameLabel inv (lo_s4356_2 z)).symm.trans ((below _ pos2 unit2 (smaller2.trans_le room)).trans (sameLabel inv (hi_s4356_2 z)))
    have tail : P (L t 26) ↔ P 1 :=
      UniversalIntegerRelay.pure_wallet inv below t 26 (by decide) (by unfold t a; omega)
        (headroom.trans (Nat.mul_le_mul_left 32 room))
    rw [hL' 26 (by decide)] at tail
    exact q1.trans (q2.trans (tail))
  refine ⟨C_s4356_0 z,pos0,unit0,fee0,small,cap,?_,?_⟩
  · intro P inv X below paid
    have entry := sameLabel inv (entry_s4356 z)
    rw [←hB'] at entry
    have q := (sameLabel inv (lo_s4356_0 z)).symm.trans ((below _ pos0 unit0 paid).trans (sameLabel inv (hi_s4356_0 z)))
    exact entry.trans (q.trans (exit P inv X below paid.le))
  · intro P inv below
    exact (sameLabel inv (hi_s4356_0 z)).trans (exit P inv _ below le_rfl)

#print axioms phase_4356

private theorem base_s1929 :
    (2:ℕ)^(812+66*1929) ≡ 19174 [MOD 3^(8+2)] := by
  let bits := [true,true,true,true,true,false,true,false,false,false,true,true,true,true,true,true,false]
  have h := fold_mod (3^(8+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*1929 := by decide +kernel
  have hr : bits.foldl (resStep (3^(8+2))) 1=19174 := by decide +kernel
  rw [he,hr] at h
  exact h

private theorem entry_s1929 (z : ℕ) :
    shortcutStep^[5] (Braw 53215 59049 z)=shortcutStep^[1] (Lraw 53215 59049 4 z) := by
  exact affineMeet 5 1 981643485882453789245428 61352717867653361827839 34039430962764853542912 34039430962764853542912 92029076801480042741759 102118292888294560628736 z _ _
    (by unfold Braw; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1929_0 (z : ℕ) := 919252793364090242512411+1020031160299843366158336*z
private theorem fee_s1929_0 (z : ℕ) :
    0<C_s1929_0 z ∧ C_s1929_0 z%9=1 ∧ W (C_s1929_0 z)=81000*C_s1929_0 z := by
  refine ⟨by unfold C_s1929_0; omega,by unfold C_s1929_0; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s1929_0
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s1929_0 (z : ℕ) :
    shortcutStep^[17] (C_s1929_0 z)=shortcutStep^[2] (Lraw 53215 59049 4 z) := by
  exact affineMeet 17 2 919252793364090242512411 61352717867653361827839 7782220156096217088 17019715481382426771456 138043615202220064112639 153177439332441840943104 z _ _
    (by unfold C_s1929_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1929_0 (z : ℕ) :
    shortcutStep^[22] (9*C_s1929_0 z-1)=shortcutStep^[5] (Lraw 53215 59049 6 z) := by
  exact affineMeet 22 5 8273275140276812182611698 15338179466913340456959 2188749418902061056 531866108793200836608 116474300326873179095039 129243464436747803295744 z _ _
    (by unfold C_s1929_0; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1929_1 (z : ℕ) := 344719797511533840942139+382511685112441262309376*z
private theorem fee_s1929_1 (z : ℕ) :
    0<C_s1929_1 z ∧ C_s1929_1 z%9=1 ∧ W (C_s1929_1 z)=81000*C_s1929_1 z := by
  refine ⟨by unfold C_s1929_1; omega,by unfold C_s1929_1; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s1929_1
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s1929_1 (z : ℕ) :
    shortcutStep^[15] (C_s1929_1 z)=shortcutStep^[1] (Lraw 53215 59049 6 z) := by
  exact affineMeet 15 1 344719797511533840942139 15338179466913340456959 11673330234144325632 8509857740691213385728 23007269200370010685439 25529573222073640157184 z _ _
    (by unfold C_s1929_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1929_1 (z : ℕ) :
    shortcutStep^[20] (9*C_s1929_1 z-1)=shortcutStep^[4] (Lraw 53215 59049 8 z) := by
  exact affineMeet 20 4 3102478177603804568479250 3834544866728335114239 3283124128353091584 265933054396600418304 19412383387812196515839 21540577406124633882624 z _ _
    (by unfold C_s1929_1; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1929_2 (z : ℕ) := 153208798894015040418715+170005193383307227693056*z
private theorem fee_s1929_2 (z : ℕ) :
    0<C_s1929_2 z ∧ C_s1929_2 z%9=1 ∧ W (C_s1929_2 z)=81000*C_s1929_2 z := by
  refine ⟨by unfold C_s1929_2; omega,by unfold C_s1929_2; omega,?_⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C_s1929_2
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

private theorem lo_s1929_2 (z : ℕ) :
    shortcutStep^[20] (C_s1929_2 z)=shortcutStep^[2] (Lraw 53215 59049 8 z) := by
  exact affineMeet 20 2 153208798894015040418715 3834544866728335114239 162129586585337856 1063732217586401673216 8627725950138754007039 9573589958277615058944 z _ _
    (by unfold C_s1929_2; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1929_2 (z : ℕ) :
    shortcutStep^[17] (9*C_s1929_2 z-1)=shortcutStep^[0] (Lraw 53215 59049 7 z) := by
  exact affineMeet 17 0 1378879190046135363768434 7669089733456670228479 11673330234144325632 8509857740691213385728 7669089733456670228479 8509857740691213385728 z _ _
    (by unfold C_s1929_2; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1929_3 (z : ℕ) := 153208798894015040418706+170005193383307227693056*z
private theorem fee_s1929_3 (z : ℕ) :
    0<C_s1929_3 z ∧ C_s1929_3 z%9=1 ∧ W (C_s1929_3 z)=243000*C_s1929_3 z := by
  refine ⟨by unfold C_s1929_3; omega,by unfold C_s1929_3; omega,?_⟩
  apply price314low
  · unfold C_s1929_3; omega
  · unfold C_s1929_3; omega
  · unfold C_s1929_3
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  · unfold C_s1929_3
    rintro ⟨⟨q,hq⟩,_⟩
    omega

private theorem lo_s1929_3 (z : ℕ) :
    shortcutStep^[17] (C_s1929_3 z)=shortcutStep^[0] (Lraw 53215 59049 7 z) := by
  exact affineMeet 17 0 153208798894015040418706 7669089733456670228479 1297036692682702848 8509857740691213385728 7669089733456670228479 8509857740691213385728 z _ _
    (by unfold C_s1929_3; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1929_3 (z : ℕ) :
    shortcutStep^[35] (9*C_s1929_3 z-1)=shortcutStep^[11] (Lraw 53215 59049 14 z) := by
  exact affineMeet 35 11 1378879190046135363768353 59914763542630236159 44530220924928 32462531054272512 5182480770159335178239 5750639988671212683264 z _ _
    (by unfold C_s1929_3; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def C_s1929_4 (z : ℕ) := 284040360498395193643+315179916321896792064*z
private theorem fee_s1929_4 (z : ℕ) :
    0<C_s1929_4 z ∧ C_s1929_4 z%9=1 ∧ W (C_s1929_4 z)=122000*C_s1929_4 z := by
  refine ⟨by unfold C_s1929_4; omega,by unfold C_s1929_4; omega,?_⟩
  apply price303high
  · unfold C_s1929_4; omega
  · unfold C_s1929_4; omega
  · unfold C_s1929_4
    rintro ⟨q,hq⟩
    norm_num at hq
    omega

private theorem lo_s1929_4 (z : ℕ) :
    shortcutStep^[8] (C_s1929_4 z)=shortcutStep^[1] (Lraw 53215 59049 14 z) := by
  exact affineMeet 8 1 284040360498395193643 59914763542630236159 1231171548132409344 33241631799575052288 89872145313945354239 99724895398725156864 z _ _
    (by unfold C_s1929_4; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem hi_s1929_4 (z : ℕ) :
    shortcutStep^[10] (9*C_s1929_4 z-1)=shortcutStep^[2] (Lraw 53215 59049 15 z) := by
  exact affineMeet 10 2 2556363244485556742786 29957381771315118079 2770135983297921024 8310407949893763072 67404108985459015679 74793671549043867648 z _ _
    (by unfold C_s1929_4; omega) (by unfold Lraw; omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Published seed path on t=1929 mod 6561, now with exact
first-donor wallet and a ready arm at its own matching Below. -/
theorem phase_1929 (v : ℕ) : ∃ C, Packet (1929+6561*v) C false 15 16 := by
  let t := 1929+6561*v
  obtain ⟨z,hB,hL⟩ := phase_shape 8 53215 1929 19174 33925 base_s1929
    (by decide +kernel) (by decide +kernel) (by decide) v
  have hB' : B t=Braw 53215 59049 z := hB
  have hL' : ∀ n, n≤64 → L t n=Lraw 53215 59049 n z := hL
  have parentFee : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  obtain ⟨pos0,unit0,fee0⟩ := fee_s1929_0 z
  have small : W (C_s1929_0 z)<W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s1929_0 Braw
    omega
  have cap : 16*W (C_s1929_0 z)<15*W (B t) := by
    rw [fee0,parentFee,hB']
    unfold C_s1929_0 Braw
    omega
  have headroom : 3*W (B t)≤32*W (C_s1929_0 z) := by
    rw [fee0,parentFee,hB']
    unfold C_s1929_0 Braw
    omega
  obtain ⟨pos1,unit1,fee1⟩ := fee_s1929_1 z
  have smaller1 : W (C_s1929_1 z)<W (C_s1929_0 z) := by
    rw [fee1,fee0]
    unfold C_s1929_1 C_s1929_0
    omega
  obtain ⟨pos2,unit2,fee2⟩ := fee_s1929_2 z
  have smaller2 : W (C_s1929_2 z)<W (C_s1929_0 z) := by
    rw [fee2,fee0]
    unfold C_s1929_2 C_s1929_0
    omega
  obtain ⟨pos3,unit3,fee3⟩ := fee_s1929_3 z
  have smaller3 : W (C_s1929_3 z)<W (C_s1929_0 z) := by
    rw [fee3,fee0]
    unfold C_s1929_3 C_s1929_0
    omega
  obtain ⟨pos4,unit4,fee4⟩ := fee_s1929_4 z
  have smaller4 : W (C_s1929_4 z)<W (C_s1929_0 z) := by
    rw [fee4,fee0]
    unfold C_s1929_4 C_s1929_0
    omega
  have exit (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
      (X : ℕ) (below : TriplingAgreementBelowWith W P X) (room : W (C_s1929_0 z)≤W X) :
      P (Lraw 53215 59049 6 z) ↔ P 1 := by
    have q1 := (sameLabel inv (lo_s1929_1 z)).symm.trans ((below _ pos1 unit1 (smaller1.trans_le room)).trans (sameLabel inv (hi_s1929_1 z)))
    have q2 := (sameLabel inv (lo_s1929_2 z)).symm.trans ((below _ pos2 unit2 (smaller2.trans_le room)).trans (sameLabel inv (hi_s1929_2 z)))
    have q3 := (sameLabel inv (lo_s1929_3 z)).symm.trans ((below _ pos3 unit3 (smaller3.trans_le room)).trans (sameLabel inv (hi_s1929_3 z)))
    have q4 := (sameLabel inv (lo_s1929_4 z)).symm.trans ((below _ pos4 unit4 (smaller4.trans_le room)).trans (sameLabel inv (hi_s1929_4 z)))
    have tail : P (L t 15) ↔ P 1 :=
      UniversalIntegerRelay.pure_wallet inv below t 15 (by decide) (by unfold t a; omega)
        (headroom.trans (Nat.mul_le_mul_left 32 room))
    rw [hL' 15 (by decide)] at tail
    exact q1.trans (q2.trans (q3.trans (q4.trans (tail))))
  refine ⟨C_s1929_0 z,pos0,unit0,fee0,small,cap,?_,?_⟩
  · intro P inv X below paid
    have entry := sameLabel inv (entry_s1929 z)
    rw [←hB'] at entry
    have q := (sameLabel inv (lo_s1929_0 z)).symm.trans ((below _ pos0 unit0 paid).trans (sameLabel inv (hi_s1929_0 z)))
    exact entry.trans (q.trans (exit P inv X below paid.le))
  · intro P inv below
    exact (sameLabel inv (hi_s1929_0 z)).trans (exit P inv _ below le_rfl)

#print axioms phase_1929

end CollatzConjecture.PureFractionalSeedRelays
