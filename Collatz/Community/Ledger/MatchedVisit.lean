import Collatz.Community.Ledger.ThreeHalvingBarrier
import Collatz.Community.Ledger.MixedVisitRefinement
import Collatz.Community.Ledger.LongMergerConstruction

/- Same first 48 parities, same residue 3 mod 9, different access to
   smaller visitors. No forward orbit search is required. -/
namespace CollatzConjecture.MatchedVisit
open Function TwoHalvingBarrier ThreeHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2400000

def odds (a b c i : ℕ) : ℕ :=
  i-(if i≤a then 0 else if i≤b then 1 else if i≤c then 2 else 3)

def Pattern (H n a b c : ℕ) := ∀ i≤H, shortcutOddCount i n=odds a b c i

def Safe (n : ℕ) := ∀ i, 0 < i → i ≤ 71 → n<shortcutStep^[i] n

theorem preserve {n r a b c H : ℕ} (hr : Pattern H r a b c)
    (he : n ≡ r [MOD 2^H]) : Pattern H n a b c := by
  intro i hi
  have h : n%2^i=r%2^i := he.of_dvd (pow_dvd_pow 2 hi)
  rw [←shortcutOddCount_mod_pow i n,h,shortcutOddCount_mod_pow]
  exact hr i hi

theorem schedule {H a b c : ℕ} (ha : 6≤a) (hb : a+2≤b) (hc : b+2≤c) :
    ∃ r, 0<r ∧ Pattern H r a b c := by
  apply LongMergerConstruction.realize (odds a b c) H 0 (by unfold odds; omega)
  intro i _
  unfold odds
  split_ifs <;> omega

theorem parity {n H a b c i : ℕ} (ha : 6≤a) (hb : a+2≤b) (hc : b+2≤c)
    (hp : Pattern H n a b c) (hi : i<H) :
    shortcutStep^[i] n%2=0 ↔ i=a ∨ i=b ∨ i=c := by
  have h := shortcutOddCount_succ_last i n
  rw [hp (i+1) hi,hp i hi.le] at h
  unfold odds at h
  split_ifs at h <;> omega

private theorem ratio (k : ℕ) (hk : 6≤k) : 2^(k+3)<3^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ _ (k+3),pow_succ 3]; omega

theorem safe {H n a b c : ℕ} (ha : 6≤a) (hb : a+2≤b) (_hc : b+2≤c) (hH : 48≤H) (hn : 0<n)
    (hp : Pattern H n a b c) : Safe n := by
  intro i hi hu
  have hgr : 2^i<3^shortcutOddCount i n := by
    by_cases hh : i≤H
    · rw [hp i hh]
      have aux : i≤odds a b c i+3 := by unfold odds;split_ifs <;> omega
      by_cases h1 : i≤a
      · rw [odds,ite_eq_left h1,Nat.sub_zero]
        exact Nat.pow_lt_pow_left (by decide) hi.ne'
      have h2 : 6≤odds a b c i := by unfold odds;split_ifs <;> omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) aux) (ratio _ h2)
    · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show H ≤ i by omega)
      have hk : 45 ≤ shortcutOddCount i n := by
        rw [hs,shortcutOddCount_iterate_add,hp H le_rfl]
        unfold odds;split_ifs <;> omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hu)
        (lt_of_lt_of_le (by decide : 2^71<3^45) (Nat.pow_le_pow_right (by decide) hk))
  have hx := shortcutSlope_mul_le_shortcutIterate i n
  rw [shortcutSlope_eq_three_pow] at hx
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right hgr hn).trans_le hx)

def Barrier (n H K d : ℕ) :=
  ∀ f≤H, ∀ m j : ℕ, 0 < m → m<n → shortcutStep^[j] m=shortcutStep^[f] n →
    shortcutOddCount f n+K < shortcutOddCount j m ∧ f+d ≤ j

theorem slow {H n K d a b c : ℕ} (ha : 6≤a) (hb : a+2≤b) (hc : b+2≤c)
    (hH : 48≤H) (h71 : H≤71) (hn : 3<n) (hp : Pattern H n a b c)
    (hk : 0<K) (hd : 3^K ∣ n-3) (hclock : 2^d ≤ 4*3^K) :
    Barrier n H K d := by
  intro f hf m j hm hlt hs
  have hcnt : f ≤ shortcutOddCount f n+3 := by rw [hp _ hf]; unfold odds;split_ifs <;> omega
  have hsep : Separated f n := by
    intro i hi he
    have := (parity ha hb hc hp (by omega : i<H)).mp he
    have ht := parity ha hb hc hp (by omega : i+1<H)
    omega
  have hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n :=
    fun i hi hil => safe ha hb hc hH (by omega) hp i hi (by omega)
  have ht := ThreeHalvingBarrier.clock hn hk hd hcnt hsep hsafe hm hlt hs
  refine ⟨ThreeHalvingBarrier.all_visits hn hk hd hcnt hsep hsafe hm hlt hs,?_⟩
  by_contra! hx
  have h1 := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) (show j+1≤f+d by omega)
  rw [pow_succ,pow_add] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left (2^f) hclock)
  rw [pow_succ] at ht
  linarith only [ht,h2]

def Good (n a b c : ℕ) :=
  3<n ∧ n<2^71 ∧ n%9=3 ∧ Pattern 48 n a b c ∧ Safe n ∧ ¬2^35 ∣ n+1

private theorem good {n a b c : ℕ} (ha : 6≤a) (ha' : a<35) (hb : a+2≤b) (hc : b+2≤c)
    (hn : 0<n) (hu : n<2^71) (h9 : n%9=3) (hp : Pattern 48 n a b c) :
    Good n a b c := by
  have h6 := hp 6 (by decide)
  rw [odds,ite_eq_left ha,Nat.sub_zero] at h6
  have h64 : 2^6 ∣ n+1 :=
    ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right 6).dvd_of_dvd_mul_left
      ⟨_,(FirstForkClock.full h6).symm⟩
  have := Nat.le_of_dvd (Nat.succ_pos n) h64
  refine ⟨by norm_num at this;omega,hu,h9,hp,safe ha hb hc (by decide) hn hp,?_⟩
  rintro ⟨v,hv⟩
  have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have he := shortcutOddCount_two_pow_mul_sub_one 35 hvp
  rw [←hv,Nat.add_sub_cancel,hp 35 (by decide)] at he
  unfold odds at he
  split_ifs at he <;> omega

/-- Any chosen positions of three isolated halvings after six opening
    odds, the first before time 35. Both starts survive 71 steps. -/
theorem pair {a b c : ℕ} (ha : 6≤a) (ha' : a<35) (hb : a+2≤b) (hc : b+2≤c) (hl : c<48) :
    ∃ p n, Good p a b c ∧ Good n a b c ∧ p ≡ n [MOD 2^48] ∧ p≠n ∧
      (∃ J≤18, OddForkConstruction.Contact p 1 J) ∧ MeetsSmaller p ∧
      3^14 ∣ n-3 ∧ Barrier n 48 14 24 := by
  obtain ⟨r,_,hr⟩ := schedule (H:=48) ha hb hc
  have ho : r%2=1 := by
    have h := parity ha hb hc hr (by decide : 0<48)
    rw [iterate_zero_apply] at h
    omega
  obtain ⟨p,J,hp,hpu,hpr,hp9,hJ,hC,hM⟩ :=
    MixedVisitRefinement.first53 ho (by decide : 3 ∣ 3)
  have hpr' := hpr.of_dvd (pow_dvd_pow 2 (by decide : 48≤53))
  have hgp := good ha ha' hb hc hp hpu hp9 (preserve hr hpr')
  let cp : Nat.Coprime (2^48) (3^14) := by decide
  let w := Nat.chineseRemainder cp r 3
  let n := w.val
  have hnu : n<2^71 := lt_trans (Nat.chineseRemainder_lt_mul cp r 3 (by decide) (by decide)) (by decide)
  have hn9 : n%9=3 := w.property.2.of_dvd (by decide : 9 ∣ 3^14)
  have hpn := preserve hr w.property.1
  have hgn := good ha ha' hb hc (show 0<n by omega) hnu hn9 hpn
  have hd : 3^14 ∣ n-3 := (Nat.modEq_iff_dvd' hgn.1.le).mp w.property.2.symm
  have hslow := slow ha hb hc (by decide : 48≤48) (by decide) hgn.1 hpn
    (by decide : 0<14) hd (by decide : 2^24 ≤ 4*3^14)
  refine ⟨p,n,hgp,hgn,hpr'.trans w.property.1.symm,?_,⟨J,hJ,hC⟩,hM,hd,hslow⟩
  intro he
  obtain ⟨m,hm,hlt,_,hs⟩ := hC
  rw [he] at hs hlt
  have := (hslow 1 (by decide) m J hm hlt hs).2
  omega
#print axioms pair

/-- A fixed example with three separated halvings in the full horizon.
    Its four odd runs have lengths 13, 30, 10 and 15. -/
def exampleStart : ℕ := 1319047644675594035199

private theorem block {x v y a : ℕ} (hx : x+1=2^a*v) (hy : 3^a*v=2*y+1) :
    shortcutOddCount a x=a ∧ shortcutOddCount (a+1) x=a ∧ shortcutStep^[a+1] x=y := by
  have hv : 0<v := Nat.pos_of_ne_zero (by rintro rfl;simp at hx)
  have ho := shortcutOddCount_two_pow_mul_sub_one a hv
  have he := shortcutIterate_two_pow_mul_sub_one_add_one a hv
  rw [←hx,Nat.add_sub_cancel] at ho he
  have h2 : shortcutStep^[a] x=2*y := by omega
  rw [shortcutOddCount_succ_last,iterate_succ_apply',ho,h2,shortcutStep_two_mul]
  omega

private theorem mono (n u v : ℕ) (h : u≤v) :
    shortcutOddCount u n ≤ shortcutOddCount v n ∧
      shortcutOddCount v n+u ≤ shortcutOddCount u n+v := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shortcutOddCount_iterate_add]
  have := shortcutOddCount_le w (shortcutStep^[u] n)
  omega

theorem example_pattern : Pattern 71 exampleStart 13 44 55 := by
  let n := exampleStart
  let x : ℕ := 128356201049934515929087
  let y : ℕ := 12306218755216985979903122431
  let z : ℕ := 354819292615628811097314197503
  obtain ⟨ha,ha',hx⟩ := block (x:=n) (v:=161016558187938725) (y:=x) (a:=13) (by decide) (by decide)
  obtain ⟨hb,hb',hy⟩ := block (x:=x) (v:=119541027629687) (y:=y) (a:=30) (by decide) (by decide)
  obtain ⟨hc,hc',hz⟩ := block (x:=y) (v:=12017791753141587870999143) (y:=z) (a:=10) (by decide) (by decide)
  have hd : shortcutOddCount 15 z=15 := by
    rw [show z=2^15*10828225482654687838663153-1 by decide,shortcutOddCount_two_pow_mul_sub_one _ (by decide)]
  have b1 : shortcutOddCount 44 n=43 := by
    rw [show 44=13+1+30 by rfl,shortcutOddCount_iterate_add,ha',hx,hb]
  have b2 : shortcutOddCount 45 n=43 := by
    rw [show 45=13+1+(30+1) by rfl,shortcutOddCount_iterate_add,ha',hx,hb']
  have h45 : shortcutStep^[45] n=y := by rw [show 45=30+1+(13+1) by rfl,iterate_add_apply,hx,hy]
  have c1 : shortcutOddCount 55 n=53 := by
    rw [show 55=45+10 by rfl,shortcutOddCount_iterate_add,b2,h45,hc]
  have c2 : shortcutOddCount 56 n=53 := by
    rw [show 56=45+(10+1) by rfl,shortcutOddCount_iterate_add,b2,h45,hc']
  have h56 : shortcutStep^[56] n=z := by rw [show 56=10+1+45 by rfl,iterate_add_apply,h45,hz]
  have e : shortcutOddCount 71 n=68 := by
    rw [show 71=56+15 by rfl,shortcutOddCount_iterate_add,c2,h56,hd]
  intro i hi
  change shortcutOddCount i n=_
  unfold odds
  split_ifs
  · have := shortcutOddCount_le i n
    have := mono n i 13 (by omega)
    omega
  · have := mono n (13+1) i (by omega)
    have := mono n i 44 (by omega)
    omega
  · have := mono n 45 i (by omega)
    have := mono n i 55 (by omega)
    omega
  · have := mono n 56 i (by omega)
    have := mono n i 71 hi
    omega

/-- No visitor at ANY of the first 71 visits can have lag below 16,
    or at most nine excess odds. This is a necessary condition only. -/
theorem example_bound :
    3<exampleStart ∧ exampleStart<2^71 ∧ exampleStart%9=3 ∧
    ¬2^35 ∣ exampleStart+1 ∧ Safe exampleStart ∧ Barrier exampleStart 71 9 16 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · exact safe (by decide) (by decide) (by decide) (by decide) (by decide) example_pattern
  · exact slow (by decide) (by decide) (by decide) (by decide) le_rfl
      (by decide) example_pattern (by decide) (by decide) (by decide)

#print axioms example_pattern
#print axioms example_bound

open Finset
/-- Count isolated placements, independently of any arithmetic lift. -/
def triples : Finset (Σ _a : ℕ, Σ _b : ℕ, ℕ) :=
  (Ico 6 35).sigma fun a => (Ico (a+2) 46).sigma fun b => Ico (b+2) 48

set_option maxRecDepth 8000 in
theorem triple_count : triples.card=9715 := by
  unfold triples
  simp only [card_sigma,Nat.card_Ico]
  decide

private theorem places {a b c : ℕ} (h : ⟨a,b,c⟩ ∈ triples) :
    6≤a ∧ a<35 ∧ a+2≤b ∧ b+2≤c ∧ c<48 := by
  simp only [triples,mem_sigma,mem_Ico] at h
  omega

/-- Different placements give different starts, on either side. -/
theorem unique {a b c d e g n : ℕ} (hx : ⟨a,b,c⟩ ∈ triples) (hy : ⟨d,e,g⟩ ∈ triples)
    (hp : Pattern 48 n a b c) (hq : Pattern 48 n d e g) : a=d ∧ b=e ∧ c=g := by
  obtain ⟨ha,_,hb,hc,hl⟩ := places hx
  obtain ⟨hd,_,he,hg,hm⟩ := places hy
  have hs (i : ℕ) (hi : i<48) : (i=a ∨ i=b ∨ i=c) ↔ (i=d ∨ i=e ∨ i=g) :=
    (parity ha hb hc hp hi).symm.trans (parity hd he hg hq hi)
  have h1 := (hs a (by omega)).mp (by omega)
  have h2 := (hs d (by omega)).mpr (by omega)
  have h3 := (hs b (by omega)).mp (by omega)
  have h4 := (hs e (by omega)).mpr (by omega)
  have h5 := (hs c hl).mp (by omega)
  omega

def Match (p n : ℕ) :=
  p%2^48=n%2^48 ∧ p%9=3 ∧ n%9=3 ∧ p<2^71 ∧ n<2^71 ∧
  3<p ∧ 3<n ∧ ¬2^35 ∣ p+1 ∧ ¬2^35 ∣ n+1 ∧ Safe p ∧ Safe n ∧
  (∃ J≤18, OddForkConstruction.Contact p 1 J) ∧ MeetsSmaller p ∧
  Barrier n 48 14 24

/-- A set of distinct matched pairs with injective coordinates. -/
theorem many_pairs :
    ∃ S : Finset (ℕ × ℕ), S.card=9715 ∧ Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) ∧
      (∀ t ∈ S, t.1≠t.2 ∧ Match t.1 t.2) := by
  classical
  have pick (q : ↥triples) : ∃ t : ℕ × ℕ, t.1≠t.2 ∧ Match t.1 t.2 ∧
      Pattern 48 t.1 q.val.1 q.val.2.1 q.val.2.2 ∧ Pattern 48 t.2 q.val.1 q.val.2.1 q.val.2.2 := by
    rcases q with ⟨⟨a,b,c⟩,hq⟩
    obtain ⟨ha,ha',hb,hc,hl⟩ := places hq
    obtain ⟨p,n,⟨hp,hpu,hp9,hpp,hps,hp35⟩,⟨hn,hnu,hn9,hnp,hns,hn35⟩,he,hne,hj,hm,_,hs⟩ :=
      pair ha ha' hb hc hl
    exact ⟨(p,n),hne,⟨he,hp9,hn9,hpu,hnu,hp,hn,hp35,hn35,hps,hns,hj,hm,hs⟩,hpp,hnp⟩
  choose f hf using pick
  have same {s t : ↥triples} {n : ℕ}
      (hs : Pattern 48 n s.val.1 s.val.2.1 s.val.2.2)
      (ht : Pattern 48 n t.val.1 t.val.2.1 t.val.2.2) : s=t := by
    rcases s with ⟨⟨a,b,c⟩,h⟩
    rcases t with ⟨⟨d,e,g⟩,h'⟩
    obtain ⟨rfl,rfl,rfl⟩ := unique h h' hs ht
    rfl
  have fst {s t : ↥triples} (h : (f s).1=(f t).1) : s=t := by
    have hx := (hf s).2.2.1
    rw [h] at hx
    exact same hx (hf t).2.2.1
  have snd {s t : ↥triples} (h : (f s).2=(f t).2) : s=t := by
    have hx := (hf s).2.2.2
    rw [h] at hx
    exact same hx (hf t).2.2.2
  refine ⟨univ.image f,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective f from fun _ _ h => fst (congrArg Prod.fst h)),
      card_univ,Fintype.card_coe,triple_count]
  · intro x hx y hy he
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (fst he)
  · intro x hx y hy he
    obtain ⟨s,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (snd he)
  · intro t ht
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact ⟨(hf s).1,(hf s).2.1⟩

#print axioms many_pairs

end CollatzConjecture.MatchedVisit
