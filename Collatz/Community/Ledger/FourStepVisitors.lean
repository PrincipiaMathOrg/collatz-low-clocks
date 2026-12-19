import Collatz.Community.Ledger.UniformPairDescent

/- A positive application. A 20-step surviving prefix with seven even
   inputs has one 5-bit extension of the indicated type. All lifts of
   that extension above a small floor meet at step 25 versus step 4. -/
namespace CollatzConjecture.FourStepVisitors
open Function Finset MixedVisitTally CommonContinuation
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

def Good (n : ℕ) : Prop :=
  0<n ∧ shortcutOddCount 25 n=16 ∧
    (∀ i, 0 < i → i ≤ 25 → n<shortcutStep^[i] n) ∧
    (∃ m, 0 < m ∧ m<n ∧ shortcutStep^[4] m=shortcutStep^[25] n) ∧ MeetsSmaller n

/-- Seven even departures by step 20 and the suffix OOOEE.
    The competing start is (U-1)/2, where U is the value at step 20. -/
theorem suffix {n : ℕ} (hn : 32≤n) (hc : shortcutOddCount 20 n=13)
    (hs : ∀ i, 0 < i → i ≤ 20 → n<shortcutStep^[i] n)
    (hu : shortcutStep^[20] n%32=23) : Good n := by
  let U := shortcutStep^[20] n
  have hb : UniformPairDescent.Margin n (20-13) 20 13 := by
    unfold UniformPairDescent.Margin; norm_num;omega
  have hk := UniformPairDescent.cap hs
  rw [hc] at hk
  have hsmall := UniformPairDescent.low hb hk
  have hg := hs _ (by decide) le_rfl
  let v := U/32
  have h0 : shortcutStep^[20] n=32*v+23 := by unfold v U;omega
  have h1 : shortcutStep^[21] n=48*v+35 := by
    rw [show 21=20+1 by rfl,iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[20] n%2=1)]
    omega
  have h2 : shortcutStep^[22] n=72*v+53 := by
    rw [show 22=21+1 by rfl,iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[21] n%2=1)]
    omega
  have h3 : shortcutStep^[23] n=108*v+80 := by
    rw [show 23=22+1 by rfl,iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[22] n%2=1)]
    omega
  have h4 : shortcutStep^[24] n=54*v+40 := by
    rw [show 24=23+1 by rfl,iterate_succ_apply',shortcutStep_of_mod_two_eq_zero (by omega : shortcutStep^[23] n%2=0)]
    omega
  have h5 : shortcutStep^[25] n=27*v+20 := by
    rw [show 25=24+1 by rfl,iterate_succ_apply',shortcutStep_of_mod_two_eq_zero (by omega : shortcutStep^[24] n%2=0)]
    omega
  have hq : shortcutOddCount 25 n=16 := by
    rw [shortcutOddCount_succ_last 24,shortcutOddCount_succ_last 23,shortcutOddCount_succ_last 22,
        shortcutOddCount_succ_last 21,shortcutOddCount_succ_last 20,hc,h4,h3,h2,h1,h0]
    omega
  have hx : n < shortcutStep^[25] n := by
    have ht := shortcutSlope_mul_le_shortcutIterate 25 n
    rw [shortcutSlope_eq_three_pow,hq] at ht
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right
      (by decide : (2:ℕ)^25<3^16) (by omega : 0<n)).trans_le ht)
  let m := 16*v+11
  have hs' : shortcutStep^[4] m=shortcutStep^[25] n := by
    have a : shortcutStep m=24*v+17 := by
      unfold m;rw [shortcutStep_of_mod_two_eq_one (by omega : (16*v+11)%2=1)];omega
    have b : shortcutStep (24*v+17)=36*v+26 := by
      rw [shortcutStep_of_mod_two_eq_one (by omega : (24*v+17)%2=1)];omega
    have c : shortcutStep (36*v+26)=18*v+13 := by
      rw [shortcutStep_of_mod_two_eq_zero (by omega : (36*v+26)%2=0)];omega
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep m)))=_
    rw [a,b,c,shortcutStep_of_mod_two_eq_one (by omega : (18*v+13)%2=1),h5]
    omega
  have hm : m<n := by unfold m;omega
  refine ⟨by omega,hq,?_,⟨m,by unfold m;omega,hm,hs'⟩,?_⟩
  · intro i hi hi'
    by_cases h : i≤20
    · exact hs i hi h
    interval_cases i <;> omega
  · by_contra hno
    exact not_le_of_gt hm (Linked.floor ⟨by unfold m;omega,25,4,hs'.symm⟩ hno)

/-- The unique next five bits have a closed formula since
    27 is inverse to 3^13 modulo 32. -/
def digit (b : ℕ) := (27*(55-shortcutStep^[20] b%32))%32

theorem extension {b n : ℕ} (hb : b ∈ cells 20 7) (hn : 32≤n)
    (h : n ≡ b+2^20*digit b [MOD 2^25]) :
    n%2^20=b ∧ Good n := by
  obtain ⟨hb',hc,hs,_⟩ := MixedVisitTally.mem.mp hb
  have hc' : shortcutOddCount 20 b=13 := by omega
  have hu : n%2^20=b := by
    have hd := h.of_dvd (by decide : (2:ℕ)^20 ∣ 2^25)
    unfold Nat.ModEq at hd
    rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb']
  have same (i : ℕ) (hi : i≤20) : shortcutOddCount i n=shortcutOddCount i b := by
    have hm : n ≡ b [MOD 2^20] := hu.trans (Nat.mod_eq_of_lt hb').symm
    have he := hm.of_dvd (pow_dvd_pow 2 hi)
    unfold Nat.ModEq at he
    rw [←shortcutOddCount_mod_pow i n,he,shortcutOddCount_mod_pow]
  refine ⟨hu,suffix hn ((same 20 le_rfl).trans hc') ?_ ?_⟩
  · intro i hi hi'
    have hh := shortcutSlope_mul_le_shortcutIterate i n
    rw [shortcutSlope_eq_three_pow,same i hi'] at hh
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right (hs i hi hi')
      (by omega : 0<n)).trans_le hh)
  · let q := n / 2^25
    have hd : digit b<32 := Nat.mod_lt _ (by decide)
    have hn' : n=b+2^20*(digit b+32*q) := by
      unfold Nat.ModEq at h
      unfold q
      norm_num at h hb' ⊢
      omega
    have hd' : digit b=(27*(55-shortcutStep^[20] b%32))%32 := rfl
    rw [hn',shortcutIterate_add_two_pow_mul,hc',show (3:ℕ)^13=1594323 by rfl]
    omega

theorem count : 8045 ≤ (cells 20 7).card := by
  exact (show 8045=ways 20 7 by decide).le.trans (MixedVisitTally.lower 20 7)

/-- Give one full block of 2^25 * 3^K consecutive integers
    per index, starting above 2^25 so the small-floor condition holds. -/
theorem block (b K c i : ℕ) (hb : b ∈ cells 20 7) :
    let D := 2^25*3^K
    ∃ n, n%2^20=b ∧ n ≡ c [MOD 3^K] ∧ 2^25+D*i≤n ∧ n<2^25+D*(i+1) ∧ Good n := by
  intro D
  have cp : Nat.Coprime (2^25) (3^K) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  let r := b+2^20*digit b
  let h := c+2^25*(3^K-1)
  let a := Nat.chineseRemainder cp r h
  let q := a.val
  have hq : q<D := Nat.chineseRemainder_lt_mul cp r h (by decide) (by positivity)
  let n := 2^25+q+D*i
  have hmin : 2^25+D*i≤n := by unfold n;omega
  have hmax : n<2^25+D*(i+1) := by rw [mul_add,mul_one];unfold n;omega
  have he : n ≡ 2^25+q [MOD D] :=
    (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  have h2 : n ≡ r [MOD 2^25] := by
    apply (he.of_dvd (show 2^25 ∣ D from dvd_mul_right _ _)).trans
    have hh : 2^25+q ≡ q [MOD 2^25] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_left]
    exact hh.trans a.property.1
  have h3 : n ≡ c [MOD 3^K] := by
    apply (he.of_dvd (show 3^K ∣ D from dvd_mul_left _ _)).trans
    have hh : 2^25+q ≡ 2^25+h [MOD 3^K] := a.property.2.add_left _
    have ht : 2^25+h=c+3^K*2^25 := by
      have hp : 1≤3^K := Nat.one_le_pow _ _ (by decide)
      have hh' := congrArg (fun y : ℕ => 2^25*y) (Nat.sub_add_cancel hp)
      unfold h
      linarith only [hh']
    rw [ht] at hh
    exact hh.trans (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  obtain ⟨hmod,hgood⟩ := extension hb (by omega : 32≤n) h2
  exact ⟨n,hmod,h3,hmin,hmax,hgood⟩

/-- This counts distinct starts, including when a ternary residue
    is specified. It makes no disjointness assumption about other tests. -/
private theorem count_blocks (bs : Finset ℕ) (hc : 8045≤bs.card)
    (hb : ∀ b ∈ bs, b ∈ cells 20 7) (K c L : ℕ) (hl : 2^25+(2^25*3^K)*L ≤ 2^71) :
    ∃ S : Finset ℕ, 8045*L ≤ S.card ∧
      ∀ n ∈ S, n < 2^71 ∧ n ≡ c [MOD 3^K] ∧ Good n := by
  classical
  let D := 2^25*3^K
  let F := bs ×ˢ range L
  have pick : ∀ p : ℕ × ℕ, ∃ n, p ∈ F → n%2^20=p.1 ∧ n ≡ c [MOD 3^K] ∧
        2^25+D*p.2≤n ∧ n<2^25+D*(p.2+1) ∧ Good n := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨n,h⟩ := block p.1 K c p.2 (hb p.1 (mem_product.mp hp).1)
      exact ⟨n,fun _ => h⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using pick
  refine ⟨F.image f,?_,?_⟩
  · have hinj : Set.InjOn f (↑F) := by
      intro p hp q hq he
      obtain ⟨h1,_,hl1,hu1,_⟩ := hf p hp
      obtain ⟨h2,_,hl2,hu2,_⟩ := hf q hq
      have le1 : p.2≤q.2 := by
        by_contra! h
        have := Nat.mul_le_mul_left D (show q.2+1≤p.2 by omega)
        omega
      have le2 : q.2≤p.2 := by
        by_contra! h
        have := Nat.mul_le_mul_left D (show p.2+1≤q.2 by omega)
        omega
      exact Prod.ext (by omega) (by omega)
    rw [card_image_of_injOn hinj]
    unfold F
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ hc
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨_,h3,_,hu,hg⟩ := hf p hp
    have hpL : p.2<L := mem_range.mp (mem_product.mp hp).2
    have hmul := Nat.mul_le_mul_left D (show p.2+1≤L from hpL)
    change 2^25+D*L≤2^71 at hl
    exact ⟨by omega,h3,hg⟩

theorem many (K c L : ℕ) (hl : 2^25+(2^25*3^K)*L ≤ 2^71) :
    ∃ S : Finset ℕ, 8045*L ≤ S.card ∧
      ∀ n ∈ S, n < 2^71 ∧ n ≡ c [MOD 3^K] ∧ Good n :=
  count_blocks (cells 20 7) count (fun _ h => h) K c L hl

theorem total : ∃ S : Finset ℕ, 566116546909298835 ≤ S.card ∧
    ∀ n ∈ S, n<2^71 ∧ Good n := by
  obtain ⟨S,h,hs⟩ := many 0 0 70368744177663 (by decide)
  exact ⟨S,h,fun n hn => ⟨(hs n hn).1,(hs n hn).2.2⟩⟩

theorem shifted : ∃ S : Finset ℕ, 118360904020 ≤ S.card ∧
    ∀ n ∈ S, n<2^71 ∧ n ≡ 3 [MOD 3^14] ∧ Good n :=
  many 14 3 14712356 (by decide)

/-- A refinement inside the 71-step residual. Require an independent
    surviving address for the 46 steps after the meeting. -/
noncomputable def tails := (range 17).biUnion (cells 46)

theorem tail_count : 269949794934 ≤ tails.card := by
  have hd : (↑(range 17) : Set ℕ).PairwiseDisjoint (cells 46) := by
    intro e he d hd hne
    apply disjoint_left.mpr
    intro b h1 h2
    have h3 := (MixedVisitTally.mem.mp h1).2.1
    have h4 := (MixedVisitTally.mem.mp h2).2.1
    omega
  unfold tails
  rw [card_biUnion hd]
  have ha : ∑ e ∈ range 17, ways 46 e = 269949794934 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    decide
  rw [←ha]
  exact sum_le_sum (fun e _ => MixedVisitTally.lower 46 e)

/-- Fly through the 25th step and prescribe the following 46 bits.
    The shift at time 25 has odd coefficient, hence is invertible. -/
theorem lift {b a : ℕ} (hb : b ∈ cells 20 7) (ha : a ∈ tails) :
    ∃ n : ℕ, n<2^71 ∧ n%2^20=b ∧ (shortcutStep^[25] n)%2^46=a ∧
      (32≤n → Good n ∧ ∀ i, 0 < i → i ≤ 71 → n<shortcutStep^[i] n) := by
  obtain ⟨e,_,he⟩ := mem_biUnion.mp ha
  obtain ⟨ha',_,hs,_⟩ := MixedVisitTally.mem.mp he
  let r := b+2^20*digit b
  have hr : r<2^25 := by
    have hb' := (MixedVisitTally.mem.mp hb).1
    have hd : digit b<32 := Nat.mod_lt _ (by decide)
    unfold r
    norm_num at hb' ⊢
    omega
  let M := (2:ℕ)^46
  let A := 3^shortcutOddCount 25 r
  let y := shortcutStep^[25] r
  have cp : Nat.Coprime A M := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨s,hsA,hsM⟩ := Nat.chineseRemainder cp 0 (a+(M-1)*y)
  obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp hsA
  have hp : 0<M := by unfold M;positivity
  have hu' : y+A*u ≡ a [MOD M] := by
    rw [←hu]
    have hh := hsM.add_left y
    rw [show y+(a+(M-1)*y)=a+M*y by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left y hp
      omega] at hh
    exact hh.trans (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  let n := r+2^25*(u%M)
  have hn : n<2^71 := by
    have := Nat.mod_lt u hp
    unfold n
    unfold M at this ⊢
    norm_num at hr this ⊢
    omega
  have h2 : n ≡ r [MOD 2^25] :=
    (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  have hm : n%2^20=b := by
    have h1 := h2.of_dvd (by decide : (2:ℕ)^20 ∣ 2^25)
    unfold Nat.ModEq r at h1
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (MixedVisitTally.mem.mp hb).1] at h1
  have hy : shortcutStep^[25] n ≡ a [MOD M] := by
    unfold n
    rw [shortcutIterate_add_two_pow_mul]
    have hd : u%M ≡ u [MOD M] := Nat.mod_mod _ _
    exact ((hd.mul_left A).add_left y).trans hu'
  have ha2 : (shortcutStep^[25] n)%2^46=a := Eq.trans hy (Nat.mod_eq_of_lt ha')
  refine ⟨n,hn,hm,ha2,?_⟩
  intro hn'
  have hgood := (extension hb hn' h2).2
  refine ⟨hgood,?_⟩
  intro i hi hi'
  by_cases h : i≤25
  · exact hgood.2.2.1 i hi h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 25≤ i)
  have hj' : j≤46 := by omega
  have hv := hs j (by omega) hj'
  have heq := hy.of_dvd (pow_dvd_pow 2 hj')
  unfold Nat.ModEq at heq
  have hh : shortcutOddCount j (shortcutStep^[25] n)=shortcutOddCount j a := by
    rw [←shortcutOddCount_mod_pow j (shortcutStep^[25] n),heq,shortcutOddCount_mod_pow]
  have h25 := hgood.2.2.1 25 (by decide) le_rfl
  have hx := shortcutSlope_mul_le_shortcutIterate j (shortcutStep^[25] n)
  rw [shortcutSlope_eq_three_pow,hh] at hx
  rw [hj,add_comm,iterate_add_apply]
  exact h25.trans (Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_lt_mul_of_pos_right hv (by omega : 0<shortcutStep^[25] n)).trans_le hx))

def Residual (n : ℕ) : Prop :=
  n<2^71 ∧ Good n ∧ (∀ i, 0 < i → i ≤ 71 → n<shortcutStep^[i] n) ∧
    shortcutOddCount 48 n ≤ 39 ∧ shortcutOddCount 53 n ≤ 44

/-- Disjoint from both the at-most-seven-halvings addresses at 48
    and the at-most-eight-halvings addresses at 53. -/
theorem distinct {n : ℕ} (h : Good n) :
    shortcutOddCount 48 n ≤ 39 ∧ shortcutOddCount 53 n ≤ 44 := by
  have a := shortcutOddCount_iterate_add 25 23 n
  have b := shortcutOddCount_iterate_add 25 28 n
  have := shortcutOddCount_le 23 (shortcutStep^[25] n)
  have := shortcutOddCount_le 28 (shortcutStep^[25] n)
  rw [show 48=25+23 by rfl,show 53=25+28 by rfl,a,b,h.2.1]
  omega

private theorem combine (A B : Finset ℕ) (ha : 8045≤A.card) (hb : 269949794934≤B.card)
    (ha' : ∀ x ∈ A, x ∈ cells 20 7) (hb' : ∀ y ∈ B, y ∈ tails) :
    ∃ S : Finset ℕ, 2171746100243998 ≤ S.card ∧ ∀ n ∈ S, Residual n := by
  classical
  let F := A ×ˢ B
  have pick : ∀ p : ℕ × ℕ, ∃ n, p ∈ F →
      n<2^71 ∧ n%2^20=p.1 ∧ (shortcutStep^[25] n)%2^46=p.2 ∧
      (32≤n → Good n ∧ ∀ i, 0 < i → i ≤ 71 → n<shortcutStep^[i] n) := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨n,h⟩ := lift (ha' _ (mem_product.mp hp).1) (hb' _ (mem_product.mp hp).2)
      exact ⟨n,fun _ => h⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using pick
  let S := F.image f \ range 32
  refine ⟨S,?_,?_⟩
  · have hinj : Set.InjOn f (↑F) := by
      intro p hp q hq he
      obtain ⟨_,h1,h2,_⟩ := hf p hp
      obtain ⟨_,h3,h4,_⟩ := hf q hq
      rw [he] at h1 h2
      exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
    have hs : F.image f ⊆ S ∪ range 32 := by
      intro x hx
      by_cases h : x ∈ range 32
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have ht := (card_le_card hs).trans (card_union_le _ _)
    rw [card_image_of_injOn hinj,card_range] at ht
    unfold F at ht
    rw [card_product] at ht
    have := Nat.mul_le_mul ha hb
    omega
  · intro n hn
    obtain ⟨hi,hg⟩ := mem_sdiff.mp hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,_,_,hh⟩ := hf p hp
    have ht := hh (by rw [mem_range] at hg;omega)
    exact ⟨hn,ht.1,ht.2,distinct ht.1⟩

/-- Distinct 71-step strict survivors with a positive smaller start
    reaching their 25th iterate in four steps. -/
theorem residual : ∃ S : Finset ℕ, 2171746100243998 ≤ S.card ∧ ∀ n ∈ S, Residual n :=
  combine (cells 20 7) tails count tail_count (fun _ h => h) (fun _ h => h)

#print axioms residual
#print axioms tail_count
#print axioms lift
#print axioms total
#print axioms shifted
#print axioms extension
#print axioms count
end CollatzConjecture.FourStepVisitors
