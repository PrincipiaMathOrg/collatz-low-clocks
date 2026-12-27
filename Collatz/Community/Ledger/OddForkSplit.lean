import Collatz.Community.Ledger.FourthForkClock

/- Split the leading odd run of a smaller visitor in two. Inserting
   a single halving makes each split detectable at a distinct
   ternary valuation. No search over positive parity words is needed. -/
namespace CollatzConjecture.OddForkSplit
open Function NegativePrefix OddForkIncoming OddForkConstruction OddForkFour
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The inverse test for p odds, one halving and q odds to a given z. -/
def Test (z p q : ℕ) : Prop := 2^(q+1)*(z+1) ≡ 3^q [MOD 3^(p+q)]

private theorem invert {z p q : ℕ} (ht : Test z p q) (hp : 0<p) :
    ∃ v, 0<v ∧ 3^(p+q)*v+3^q=2^(q+1)*(z+1) ∧
      shortcutStep^[p+1+q] (2^p*v-1)=z ∧ 3^q ∣ z+1 ∧ ¬3^(q+1) ∣ z+1 := by
  have hd : 3^q ∣ 2^(q+1)*(z+1) := by
    have he := Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_add_left q p)) ht
    exact Nat.dvd_of_mod_eq_zero (Eq.trans he (Nat.mod_self _))
  have hcop : Nat.Coprime (3^q) (2^(q+1)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨w,hw⟩ := hcop.dvd_of_dvd_mul_left hd
  have hwpos : 0<w := Nat.pos_of_ne_zero (by rintro rfl; simp at hw)
  have he : 3^q ≤ 2^(q+1)*(z+1) := Nat.le_of_dvd (by positivity) hd
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' he).mp (Nat.ModEq.symm ht)
  have hf : 3^(p+q)*v+3^q=2^(q+1)*(z+1) := by omega
  have hb : 3^p*v+1=2^(q+1)*w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<3^q by positivity)
    rw [mul_add,mul_one,← mul_assoc,← pow_add,add_comm q p,hf,hw,mul_left_comm]
  have hvpos : 0<v := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [pow_succ',mul_assoc,mul_zero] at hb
    omega)
  refine ⟨v,hvpos,hf,?_,⟨w,hw⟩,?_⟩
  · have hi : 3^p*v-1=2*(2^q*w-1) := by rw [pow_succ',mul_assoc] at hb; omega
    rw [add_comm (p+1) q,iterate_add_apply,iterate_succ_apply',
      shortcutIterate_two_pow_mul_sub_one,hi,shortcutStep_two_mul,
      shortcutIterate_two_pow_mul_sub_one,← hw,Nat.add_sub_cancel]
  · rintro ⟨c,hc⟩
    have hw3 : w=3*c := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^q)
      (by rw [← hw,hc,pow_succ,mul_assoc])
    obtain ⟨d,hd'⟩ := dvd_mul_of_dvd_left (dvd_pow_self 3 hp.ne') v
    rw [hw3,mul_left_comm,hd'] at hb
    omega

/-- Applicable to every negative path and any profitable split. -/
theorem split_contact {h e u z n p q : ℕ} {w : List Bool}
    (path : Path w e u) (hw : w.length=h+e) (he : 0<e)
    (hd : 2^h ∣ n+1) (hz : z+u=2^e*(n+1)) (hp : 0<p)
    (hg : 2^(p+q+1+e)<3^(p+q)) (ht : Test z p q) :
    Contact n h (p+1+q+(h+e)) ∧ 3^q ∣ z+1 ∧ ¬3^(q+1) ∣ z+1 := by
  obtain ⟨v,hv,hf,hs,ht1,ht2⟩ := invert ht hp
  have hmn : 2^p*v<n+1 := by
    have h1 : z+1≤2^e*(n+1) := by have := (bounds path).1; omega
    have h2 : 3^(p+q)*v ≤ 2^(q+1)*(2^e*(n+1)) :=
      (Nat.le_add_right _ (3^q)).trans (hf.le.trans (Nat.mul_le_mul_left _ h1))
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(p+q))
    calc
      _ = 2^p*(3^(p+q)*v) := by ring
      _ ≤ 2^p*(2^(q+1)*(2^e*(n+1))) := Nat.mul_le_mul_left _ h2
      _ = 2^(p+q+1+e)*(n+1) := by simp only [pow_add]; ring
      _ < 3^(p+q)*(n+1) := Nat.mul_lt_mul_of_pos_right hg (Nat.succ_pos _)
  have hpos : 2≤2^p*v :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤p by omega)).trans
      (Nat.le_mul_of_pos_right _ hv)
  have hi : shortcutStep^[p+1+q+(h+e)-1] (2^p*v-1)=2*shortcutStep^[h] n := by
    rw [show p+1+q+(h+e)-1=h+e-1+(p+1+q) by omega,iterate_add_apply,hs]
    exact extension hd path hw he hz
  refine ⟨⟨2^p*v-1,by omega,by omega,hi,?_⟩,ht1,ht2⟩
  conv => lhs; rw [show p+1+q+(h+e)=(p+1+q+(h+e)-1)+1 by omega,
    iterate_succ_apply',hi,shortcutStep_two_mul]

/-- A split with q final odds, in an initial run of 16 odd departures
    interrupted by one halving. -/
def Split (n q : ℕ) : Prop :=
  0<q ∧ q<14 ∧ 2^4 ∣ n+1 ∧ Test (256*n+203) (16-q) q

theorem split_fourth {n q : ℕ} (hs : Split n q) :
    Contact n 4 29 ∧ MeetsSmaller n ∧ 3 ∣ n ∧
    3^q ∣ 256*n+204 ∧ ¬3^(q+1) ∣ 256*n+204 := by
  obtain ⟨hq,hmax,hd,ht⟩ := hs
  have p16 : Path [true,true,true,true] 4 16 :=
    .dbl (.dbl (.dbl (.dbl .root rfl) rfl) rfl) rfl
  have p11 := Path.odd (v:=11) p16 (by decide) rfl
  have p88 := Path.dbl (Path.dbl (Path.dbl p11 rfl) rfl) rfl
  have p59 := Path.odd (v:=59) p88 (by decide) rfl
  have p79 := Path.odd (v:=79) (Path.dbl p59 rfl) (by decide) rfl
  have p := Path.odd (v:=53) p79 (by decide) rfl
  obtain ⟨hc,hu,hn⟩ := split_contact (h:=4) (e:=8) p rfl (by decide) hd (by ring : 256*n+203+53=2^8*(n+1))
    (by omega) (by rw [show 16-q+q=16 by omega]; decide) ht
  rw [show 16-q+1+q+(4+8)=29 by omega] at hc
  have h3 : 3 ∣ 256*n+204 := (dvd_pow_self 3 hq.ne').trans hu
  exact ⟨hc,hc.smaller,by omega,hu,hn⟩

theorem disjoint {n q r : ℕ} (hs : Split n q) (hr : Split n r) : q=r := by
  obtain ⟨_,_,_,hd,he⟩ := split_fourth hs
  obtain ⟨_,_,_,hd',he'⟩ := split_fourth hr
  rcases lt_trichotomy q r with h|h|h
  · exact False.elim (he ((pow_dvd_pow 3 h).trans hd'))
  · exact h
  · exact False.elim (he' ((pow_dvd_pow 3 h).trans hd))

/-- No smaller visitor to this edge by clock 26, regardless of word. -/
theorem outside {n q : ℕ} (hs : Split n q) {m j : ℕ} (hm : m<n)
    (he : shortcutStep^[j] m=2*shortcutStep^[4] n) : 26<j+1 := by
  by_contra! hj
  obtain ⟨_,t,hb,_⟩ := FourthForkClock.classify hs.2.2.1 hm he hj
  have hd : 3^14 ∣ 256*n+204 := by
    rw [hb]
    exact ⟨3884+4096*t,by unfold base; ring⟩
  exact (split_fourth hs).2.2.2.2 ((pow_dvd_pow 3 hs.2.1).trans hd)

/-- The split is also beyond the one-run test for this fourth visit. -/
theorem no_single {n q : ℕ} (hs : Split n q) (hu : n<2^71) :
    ¬FirstForkClock.Single n (shortcutStep^[4] n) := by
  have hd := hs.2.2.1
  have hx := shortcutIterate_add_one_of_allOdd (odd_run hd)
  have h3 := (split_fourth hs).2.2.1
  rintro ⟨a,b,v,he,hm⟩
  obtain ⟨_,c,_,hc,hv⟩ := FirstForkClock.four_odd (by omega) hu le_rfl hx he hm
  cases c with
  | zero => rw [pow_zero,one_mul] at hc hv; omega
  | succ c =>
    have hd3 : 3 ∣ n+1 := by
      rw [←hc,pow_succ',mul_assoc]
      exact dvd_mul_right _ _
    omega

/-- Closed formula for the sole allowed residue of v when n+1=2^H*v.
    21523361 is the inverse of 2 modulo 3^16. -/
def seed (H q : ℕ) := (21523361^(H+q+9)*(3^q+2^(q+1)*52)) % 3^16

private theorem inv (a b v : ℕ) :
    (2^a*v ≡ b [MOD 3^16]) ↔ (v ≡ (21523361^a*b)%3^16 [MOD 3^16]) := by
  have hi : 2^a*21523361^a ≡ 1 [MOD 3^16] := by
    rw [← mul_pow]
    simpa only [one_pow] using (Nat.ModEq.pow a (by decide : 2*21523361 ≡ 1 [MOD 3^16]))
  have hm : 2^a*((21523361^a*b)%3^16) ≡ b [MOD 3^16] := by
    have ht : (21523361^a*b)%3^16 ≡ 21523361^a*b [MOD 3^16] := Nat.mod_mod _ _
    apply (ht.mul_left (2^a)).trans
    rw [← mul_assoc]
    simpa only [one_mul] using hi.mul_right b
  constructor
  · intro he
    have cop : Nat.Coprime (3^16) (2^a) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime cop (he.trans hm.symm)
  · intro he
    exact (he.mul_left _).trans hm

theorem progression {q H n v : ℕ} (hq : 0<q) (hu : q<14) (hh : 4≤H)
    (hn : n+1=2^H*v) : Split n q ↔ v ≡ seed H q [MOD 3^16] := by
  have hd : 2^4 ∣ n+1 := (pow_dvd_pow 2 hh).trans ⟨v,hn⟩
  unfold Split Test seed
  rw [and_iff_right hq,and_iff_right hu,and_iff_right hd,show 16-q+q=16 by omega,← inv]
  have he : 2^(H+q+9)*v=2^(q+1)*(256*n+203+1)+2^(q+1)*52 := by
    rw [pow_add,pow_add]
    calc
      _ = 2^q*512*(2^H*v) := by ring
      _ = _ := by rw [← hn,pow_succ]; ring
  rw [he]
  exact ⟨fun h => h.add_right _,fun h => Nat.ModEq.add_right_cancel' _ h⟩

/-- Arbitrarily long odd stretches in each of the thirteen new classes. -/
theorem family {H q : ℕ} (hh : 4≤H) (hq : 0<q) (hu : q<14) (t : ℕ) :
    let n := 2^H*(seed H q+3^16*(t+1))-1
    AllOddShortcutPrefix H n ∧ Split n q ∧ Contact n 4 29 ∧ MeetsSmaller n := by
  intro n
  have hn : n+1=2^H*(seed H q+3^16*(t+1)) := by
    unfold n
    exact Nat.sub_add_cancel (show 0<2^H*(seed H q+3^16*(t+1)) by positivity)
  have hs : Split n q := (progression hq hu hh hn).mpr
    (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  exact ⟨odd_run ⟨_,hn⟩,hs,(split_fourth hs).1,(split_fourth hs).2.1⟩

#print axioms split_contact
#print axioms split_fourth
#print axioms disjoint
#print axioms outside
#print axioms progression
#print axioms family
end CollatzConjecture.OddForkSplit
