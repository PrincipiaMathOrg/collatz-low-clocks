import Mathlib
import Collatz.Community.Ledger.TernaryDonorPurchase

/-! # A uniform two-donor chain for the callback `243*2^q - 1430`

For every `q ≥ 30` put `d = 243*2^q - 1430`, `N₁ = 9*2^q - 53` (row 303) and
`N₂ = 243*2^(q-5) - 44` (row 224). Then
`T^4 (9 N₁ - 1) = T^4 d`, `T^5 N₁ = N₂` and `T^20 (9 N₂ - 1) = T^25 (9 d - 1)`,
so the comparison at `d` follows from the comparisons at `N₁` and `N₂`, at any rank
that places both below the caller. `N₁ < N₂·(32/27)` and `N₂ < d/32`, so both fit below
every caller `B > 9*2^q - 53`, in particular for every third dyadic sibling
(`243*2^q - 1430 < 16 B + 21450`). Here `x = 2^k` and `q = k+30`. -/

namespace CollatzConjecture.DyadicSiblingUniformChain
open Function TriplingNineStackedThree
open IndependentParentFrontier (Q)

set_option maxHeartbeats 1600000

private theorem link {f : ℕ→ℕ} {a b c : ℕ} {n : ℕ} (h : f a = b) (t : f^[n] b = c) :
    f^[n+1] a = c := by rw [iterate_succ_apply, h, t]

private theorem fwd {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (n j : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem stE (y c : ℕ) (h : c ≤ y) : shortcutStep (2*y - 2*c) = y - c := by
  unfold shortcutStep
  have ev : Even (2*y - 2*c) := ⟨y-c, by omega⟩
  rw [if_pos ev]
  omega

private theorem stO (y c c' : ℕ) (hc : 3*c = 2*c'+1) (h : c ≤ y) :
    shortcutStep (2*y - c) = 3*y - c' := by
  unfold shortcutStep
  rw [if_neg (Nat.not_even_iff_odd.mpr (⟨y-(c+1)/2, by omega⟩ : Odd (2*y - c)))]
  omega

private theorem sE {A c A' c' x : ℕ} (hx : 1 ≤ x) (hA : A = 2*A') (hc : c = 2*c')
    (hle : c' ≤ A') : shortcutStep (A*x - c) = A'*x - c' := by
  subst hA hc
  rw [mul_assoc]
  exact stE _ _ (le_trans hle (Nat.le_mul_of_pos_right A' hx))

private theorem sO {A c A' c' x : ℕ} (a : ℕ) (hx : 1 ≤ x) (hA : A = 2*a) (hA' : A' = 3*a)
    (hc : 3*c = 2*c'+1) (hle : c ≤ a) : shortcutStep (A*x - c) = A'*x - c' := by
  subst hA hA'
  rw [mul_assoc, mul_assoc]
  exact stO _ _ _ hc (le_trans hle (Nat.le_mul_of_pos_right a hx))

theorem lowDonor (x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[4] (86973087744*x - 478) = 48922361856*x - 268 :=
  link (n := 3) (sE (A := 86973087744) (c := 478) (A' := 43486543872) (c' := 239) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 2) (sO (A := 43486543872) (c := 239) (A' := 65229815808) (c' := 358) 21743271936 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 1) (sE (A := 65229815808) (c := 358) (A' := 32614907904) (c' := 179) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 0) (sO (A := 32614907904) (c := 179) (A' := 48922361856) (c' := 268) 16307453952 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (rfl))))

theorem lowCall (x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[4] (260919263232*x - 1430) = 48922361856*x - 268 :=
  link (n := 3) (sE (A := 260919263232) (c := 1430) (A' := 130459631616) (c' := 715) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 2) (sO (A := 130459631616) (c := 715) (A' := 195689447424) (c' := 1072) 65229815808 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 1) (sE (A := 195689447424) (c := 1072) (A' := 97844723712) (c' := 536) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 0) (sE (A := 97844723712) (c := 536) (A' := 48922361856) (c' := 268) hx (by norm_num) (by norm_num) (by norm_num)) (rfl))))

theorem mid (x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[5] (9663676416*x - 53) = 8153726976*x - 44 :=
  link (n := 4) (sO (A := 9663676416) (c := 53) (A' := 14495514624) (c' := 79) 4831838208 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 3) (sO (A := 14495514624) (c := 79) (A' := 21743271936) (c' := 118) 7247757312 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 2) (sE (A := 21743271936) (c := 118) (A' := 10871635968) (c' := 59) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 1) (sO (A := 10871635968) (c := 59) (A' := 16307453952) (c' := 88) 5435817984 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 0) (sE (A := 16307453952) (c := 88) (A' := 8153726976) (c' := 44) hx (by norm_num) (by norm_num) (by norm_num)) (rfl)))))

theorem highDonor (x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[20] (73383542784*x - 397) = 1377495072*x - 7 :=
  link (n := 19) (sO (A := 73383542784) (c := 397) (A' := 110075314176) (c' := 595) 36691771392 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 18) (sO (A := 110075314176) (c := 595) (A' := 165112971264) (c' := 892) 55037657088 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 17) (sE (A := 165112971264) (c := 892) (A' := 82556485632) (c' := 446) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 16) (sE (A := 82556485632) (c := 446) (A' := 41278242816) (c' := 223) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 15) (sO (A := 41278242816) (c := 223) (A' := 61917364224) (c' := 334) 20639121408 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 14) (sE (A := 61917364224) (c := 334) (A' := 30958682112) (c' := 167) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 13) (sO (A := 30958682112) (c := 167) (A' := 46438023168) (c' := 250) 15479341056 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 12) (sE (A := 46438023168) (c := 250) (A' := 23219011584) (c' := 125) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 11) (sO (A := 23219011584) (c := 125) (A' := 34828517376) (c' := 187) 11609505792 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 10) (sO (A := 34828517376) (c := 187) (A' := 52242776064) (c' := 280) 17414258688 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 9) (sE (A := 52242776064) (c := 280) (A' := 26121388032) (c' := 140) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 8) (sE (A := 26121388032) (c := 140) (A' := 13060694016) (c' := 70) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 7) (sE (A := 13060694016) (c := 70) (A' := 6530347008) (c' := 35) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 6) (sO (A := 6530347008) (c := 35) (A' := 9795520512) (c' := 52) 3265173504 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 5) (sE (A := 9795520512) (c := 52) (A' := 4897760256) (c' := 26) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 4) (sE (A := 4897760256) (c := 26) (A' := 2448880128) (c' := 13) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 3) (sO (A := 2448880128) (c := 13) (A' := 3673320192) (c' := 19) 1224440064 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 2) (sO (A := 3673320192) (c := 19) (A' := 5509980288) (c' := 28) 1836660096 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 1) (sE (A := 5509980288) (c := 28) (A' := 2754990144) (c' := 14) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 0) (sE (A := 2754990144) (c := 14) (A' := 1377495072) (c' := 7) hx (by norm_num) (by norm_num) (by norm_num)) (rfl))))))))))))))))))))

theorem highCall (x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[25] (2348273369088*x - 12871) = 1377495072*x - 7 :=
  link (n := 24) (sO (A := 2348273369088) (c := 12871) (A' := 3522410053632) (c' := 19306) 1174136684544 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 23) (sE (A := 3522410053632) (c := 19306) (A' := 1761205026816) (c' := 9653) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 22) (sO (A := 1761205026816) (c := 9653) (A' := 2641807540224) (c' := 14479) 880602513408 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 21) (sO (A := 2641807540224) (c := 14479) (A' := 3962711310336) (c' := 21718) 1320903770112 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 20) (sE (A := 3962711310336) (c := 21718) (A' := 1981355655168) (c' := 10859) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 19) (sO (A := 1981355655168) (c := 10859) (A' := 2972033482752) (c' := 16288) 990677827584 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 18) (sE (A := 2972033482752) (c := 16288) (A' := 1486016741376) (c' := 8144) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 17) (sE (A := 1486016741376) (c := 8144) (A' := 743008370688) (c' := 4072) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 16) (sE (A := 743008370688) (c := 4072) (A' := 371504185344) (c' := 2036) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 15) (sE (A := 371504185344) (c := 2036) (A' := 185752092672) (c' := 1018) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 14) (sE (A := 185752092672) (c := 1018) (A' := 92876046336) (c' := 509) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 13) (sO (A := 92876046336) (c := 509) (A' := 139314069504) (c' := 763) 46438023168 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 12) (sO (A := 139314069504) (c := 763) (A' := 208971104256) (c' := 1144) 69657034752 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 11) (sE (A := 208971104256) (c := 1144) (A' := 104485552128) (c' := 572) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 10) (sE (A := 104485552128) (c := 572) (A' := 52242776064) (c' := 286) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 9) (sE (A := 52242776064) (c := 286) (A' := 26121388032) (c' := 143) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 8) (sO (A := 26121388032) (c := 143) (A' := 39182082048) (c' := 214) 13060694016 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 7) (sE (A := 39182082048) (c := 214) (A' := 19591041024) (c' := 107) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 6) (sO (A := 19591041024) (c := 107) (A' := 29386561536) (c' := 160) 9795520512 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (link (n := 5) (sE (A := 29386561536) (c := 160) (A' := 14693280768) (c' := 80) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 4) (sE (A := 14693280768) (c := 80) (A' := 7346640384) (c' := 40) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 3) (sE (A := 7346640384) (c := 40) (A' := 3673320192) (c' := 20) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 2) (sE (A := 3673320192) (c := 20) (A' := 1836660096) (c' := 10) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 1) (sE (A := 1836660096) (c := 10) (A' := 918330048) (c' := 5) hx (by norm_num) (by norm_num) (by norm_num)) (link (n := 0) (sO (A := 918330048) (c := 5) (A' := 1377495072) (c' := 7) 459165024 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (rfl)))))))))))))))))))))))))


/-- The callback `d = 243*2^(k+30) - 1430`. -/
def callback (k : ℕ) : ℕ := 260919263232*2^k - 1430
/-- First donor `9*2^(k+30) - 53`, row 303. -/
def donorOne (k : ℕ) : ℕ := 9663676416*2^k - 53
/-- Second donor `243*2^(k+25) - 44`, row 224. -/
def donorTwo (k : ℕ) : ℕ := 8153726976*2^k - 44

theorem callback_eq (k : ℕ) : callback k = 243*2^(k+30) - 1430 := by
  unfold callback; rw [pow_add]; norm_num; ring_nf
theorem donorOne_eq (k : ℕ) : donorOne k = 9*2^(k+30) - 53 := by
  unfold donorOne; rw [pow_add]; norm_num; ring_nf
theorem donorTwo_eq (k : ℕ) : donorTwo k = 243*2^(k+25) - 44 := by
  unfold donorTwo; rw [pow_add]; norm_num; ring_nf

theorem facts (k : ℕ) : 0 < donorOne k ∧ donorOne k % 9 = 1 ∧ donorOne k % 144 = 91 ∧
    donorOne k % 128 ≠ 43 ∧ 0 < donorTwo k ∧ donorTwo k % 9 = 1 ∧ donorTwo k % 288 = 244 ∧
    donorTwo k < donorOne k ∧ 27*donorOne k < callback k := by
  have hx : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold donorOne donorTwo callback
  omega

/-- The three orbit contacts. -/
theorem contacts (k : ℕ) :
    shortcutStep^[4] (9*donorOne k - 1) = shortcutStep^[4] (callback k) ∧
    shortcutStep^[5] (donorOne k) = donorTwo k ∧
    shortcutStep^[20] (9*donorTwo k - 1) = shortcutStep^[25] (9*callback k - 1) := by
  have hx : 1 ≤ 2^k := Nat.one_le_two_pow
  have a := lowDonor (2^k) hx
  have b := lowCall (2^k) hx
  have c := mid (2^k) hx
  have e := highDonor (2^k) hx
  have f := highCall (2^k) hx
  have r1 : 9*donorOne k - 1 = 86973087744*2^k - 478 := by unfold donorOne; omega
  have r2 : 9*donorTwo k - 1 = 73383542784*2^k - 397 := by unfold donorTwo; omega
  have r3 : 9*callback k - 1 = 2348273369088*2^k - 12871 := by unfold callback; omega
  refine ⟨?_,?_,?_⟩
  · rw [r1,a]; unfold callback; rw [b]
  · unfold donorOne donorTwo; exact c
  · rw [r2,r3,e,f]

/-- Rank-free transfer: the comparison at the callback follows from the two donor comparisons. -/
theorem transfer (k : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (one : Q P (donorOne k)) (two : Q P (donorTwo k)) : Q P (callback k) := by
  obtain ⟨lo,mi,hi⟩ := contacts k
  have a := fwd inv (9*donorOne k - 1) 4
  have b := fwd inv (callback k) 4
  have c := fwd inv (donorOne k) 5
  have e := fwd inv (9*donorTwo k - 1) 20
  have f := fwd inv (9*callback k - 1) 25
  rw [lo] at a
  rw [mi] at c
  rw [hi] at e
  unfold Q at one two ⊢
  exact b.trans (a.symm.trans (one.symm.trans (c.trans (two.trans (e.trans f.symm)))))

/-- Purchase at any rank `R` that places both donors below the caller `B`. -/
theorem pay (k B : ℕ) {R : ℕ→ℕ} {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith R P B)
    (fit1 : R (donorOne k) < R B) (fit2 : R (donorTwo k) < R B) : Q P (callback k) := by
  obtain ⟨p1,u1,_,_,p2,u2,_,_,_⟩ := facts k
  exact transfer k inv (below _ p1 u1 fit1) (below _ p2 u2 fit2)

/-- Exact original price of the first donor. -/
theorem price_one (k : ℕ) : EvenCoverActualParent.W (donorOne k) = 81000*donorOne k := by
  obtain ⟨_,_,row,phase,_⟩ := facts k
  exact TernaryDonorPurchase.price row phase

/-- Exact original price of the second donor (row 224, index `27*2^(k+20) - 1`). -/
theorem price_two (k : ℕ) : EvenCoverActualParent.W (donorTwo k) = 81000*donorTwo k := by
  have hx : 1 ≤ 2^k := Nat.one_le_two_pow
  obtain ⟨K,eK⟩ : ∃ K, K = 28311552*2^k - 1 := ⟨_,rfl⟩
  have hK : donorTwo k = 244+288*K := by unfold donorTwo; omega
  have row : donorTwo k % 288 = 244 := by omega
  have quot : donorTwo k / 288 = K := by omega
  have bot : Bottom (donorTwo k) := Or.inl row
  have nd : ∀ j, 5 ≤ j → ¬ 2^j ∣ 56+72*K := by
    intro j hj ⟨m,e⟩
    obtain ⟨t,rfl⟩ : ∃ t, j = 5+t := ⟨j-5, by omega⟩
    rw [pow_add, mul_assoc] at e
    norm_num at e
    omega
  have ext : ThreeExtendedSkipRank.W (donorTwo k) = 81*donorTwo k := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨_,bad,_⟩|⟨bad,_⟩|⟨bad,_⟩)
      · exact off bot
      · rw [quot] at bad; exact nd 19 (by norm_num) bad
      · omega
      · omega), ite_eq_right (by rintro ⟨bad,_,_⟩; omega), hK, residueRank_224, ite_eq_right (by omega)]
  unfold EvenCoverActualParent.W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨_,bad⟩; rw [quot] at bad; exact nd 39 (by norm_num) bad),
    ite_eq_right (by rintro (⟨bad,_⟩|⟨bad,_⟩) <;> omega), ext]
  ring

/-- Purchase from the original wallet: both donors cost `81000` per unit. -/
theorem pay_original (k B : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P B)
    (fit : 81000*donorOne k < EvenCoverActualParent.W B) : Q P (callback k) := by
  have lt := (facts k).2.2.2.2.2.2.2.1
  exact pay k B inv below (by rw [price_one]; exact fit) (by rw [price_two]; omega)

#print axioms contacts
#print axioms transfer
#print axioms pay
#print axioms price_one
#print axioms price_two
#print axioms pay_original
end CollatzConjecture.DyadicSiblingUniformChain
