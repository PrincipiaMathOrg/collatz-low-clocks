import Collatz.Community.Ledger.PureIntegerRelayTail

namespace CollatzConjecture.UniversalIntegerRelay
open Function TriplingNineStackedThree
open private C0 C1 C2 C3 C4 C5 atom0 atom1 atom2 atom3 atom4 atom5
  mod6 power_split sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev W := EvenCoverActualParent.W
def M (h : ℕ) := 2^h-1
def K (h : ℕ) : ℕ := match h%6 with
  | 0 => 8192
  | 1 => 786432
  | 2 => 196608
  | 3 => 786432
  | 4 => 196608
  | _ => 1024
def D (h : ℕ) : ℕ := match h%6 with
  | 0 => 325
  | 1 => 2741
  | 2 => 1541
  | 3 => 2741
  | 4 => 1541
  | _ => 142
def f (h : ℕ) : ℕ := match h%6 with
  | 0 => 81000
  | 1 => 81000
  | 2 => 81000
  | 3 => 81000
  | 4 => 81000
  | _ => 243000
def A (h : ℕ) : ℕ := match h%6 with
  | 0 => 8192
  | 1 => 786432
  | 2 => 196608
  | 3 => 786432
  | 4 => 196608
  | _ => 3072
def F (h : ℕ) : ℕ := match h%6 with
  | 0 => 325
  | 1 => 2741
  | 2 => 1541
  | 3 => 2741
  | 4 => 1541
  | _ => 426

def C (h : ℕ) := K h*2^h-D h

private theorem phase (h : ℕ) : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega

/-- The same exact-price donor at arbitrary Mersenne exponent, all six phases. -/
theorem donor (h : ℕ) (hh : 64≤h) :
    0<C h ∧ C h%9=1 ∧ W (C h)=f h*C h ∧
    ∃ cl pl cu pu : ℕ,
      shortcutStep^[cl] (C h)=shortcutStep^[pl] (M h) ∧
      shortcutStep^[cu] (9*C h-1)=shortcutStep^[pu] (M (h-7)) := by
  let w := (2:ℕ)^(h-64)
  have hA : (2:ℕ)^h=2^64*w := power_split hh
  have hJ : (2:ℕ)^(h-7)=2^57*w := by
    unfold w
    rw [←pow_add]
    congr 1
    omega
  rcases phase h with ph|ph|ph|ph|ph|ph
  · have hr : w%9=4 := by
      unfold w
      rw [mod6,show (h-64)%6=2 by omega]
      decide
    let v := w/9
    have hw : w=4+9*v := by unfold v;omega
    have eq : C h=C0 v := by
      unfold C
      rw [show K h=8192 by simp [K,ph],show D h=325 by simp [D,ph],hA,hw]
      unfold C0
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom0 v
    rw [eq]
    refine ⟨pos,unit,?_,21,8,40,20,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=8 := by
      unfold w
      rw [mod6,show (h-64)%6=3 by omega]
      decide
    let v := w/9
    have hw : w=8+9*v := by unfold v;omega
    have eq : C h=C1 v := by
      unfold C
      rw [show K h=786432 by simp [K,ph],show D h=2741 by simp [D,ph],hA,hw]
      unfold C1
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom1 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=7 := by
      unfold w
      rw [mod6,show (h-64)%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by unfold v;omega
    have eq : C h=C2 v := by
      unfold C
      rw [show K h=196608 by simp [K,ph],show D h=1541 by simp [D,ph],hA,hw]
      unfold C2
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom2 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=5 := by
      unfold w
      rw [mod6,show (h-64)%6=5 by omega]
      decide
    let v := w/9
    have hw : w=5+9*v := by unfold v;omega
    have eq : C h=C3 v := by
      unfold C
      rw [show K h=786432 by simp [K,ph],show D h=2741 by simp [D,ph],hA,hw]
      unfold C3
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom3 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=1 := by
      unfold w
      rw [mod6,show (h-64)%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by unfold v;omega
    have eq : C h=C4 v := by
      unfold C
      rw [show K h=196608 by simp [K,ph],show D h=1541 by simp [D,ph],hA,hw]
      unfold C4
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom4 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=2 := by
      unfold w
      rw [mod6,show (h-64)%6=1 by omega]
      decide
    let v := w/9
    have hw : w=2+9*v := by unfold v;omega
    have eq : C h=C5 v := by
      unfold C
      rw [show K h=1024 by simp [K,ph],show D h=142 by simp [D,ph],hA,hw]
      unfold C5
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom5 v
    rw [eq]
    refine ⟨pos,unit,?_,15,5,34,17,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi

theorem exact_price (h : ℕ) (hh : 64≤h) :
    W (C h)=81000*(A h*2^h-F h) := by
  rw [(donor h hh).2.2.1]
  rcases phase h with ph|ph|ph|ph|ph|ph <;>
    simp only [C,K,D,f,A,F,ph] <;> omega

/-- Every subsequent donor is strictly cheaper, at the original rank. -/
theorem cheaper (h : ℕ) (hh : 71≤h) : W (C (h-7))<W (C h) := by
  rw [exact_price (h-7) (by omega),exact_price h (by omega)]
  have hp : (2:ℕ)^h=128*2^(h-7) := power_split (by omega : 7≤h)
  have pos : 0<(2:ℕ)^(h-7) := Nat.two_pow_pos _
  rw [hp]
  rcases phase h with ph|ph|ph|ph|ph|ph
  · have ph' : (h-7)%6=5 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=0 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=1 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=2 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=3 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=4 := by omega
    simp only [A,F,ph,ph']
    omega

private theorem terminal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (lo : 57≤h) (hi : h≤63) : P (M h) ↔ P 1 := by
  have z : shortcutStep^[h+490] (M h)=1 := by
    interval_cases h <;> decide +kernel
  exact sameLabel inv (j:=0) (b:=1) z

/-- One affordable first donor suffices at any exponent; all subsequent
payments strictly decrease, terminating in the seven finite ordinary labels. -/
theorem tail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (h : ℕ) (hh : 57≤h) (paid : 64≤h → W (C h)<W X) : P (M h) ↔ P 1 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases stop : h<64
    · exact terminal inv h hh (by omega)
    · have h64 : 64≤h := by omega
      obtain ⟨pos,unit,fee,cl,pl,cu,pu,lo,hi⟩ := donor h h64
      have edge := (sameLabel inv lo).symm.trans ((below _ pos unit (paid h64)).trans (sameLabel inv hi))
      apply edge.trans
      apply ih (h-7) (by omega) (by omega)
      intro next
      exact (cheaper h (by omega)).trans (paid h64)

/-- The upper arm of the initial donor uses only strictly cheaper payments. -/
theorem upper_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (hh : 64≤h) (below : TriplingAgreementBelowWith W P (C h)) :
    P (9*C h-1) ↔ P 1 := by
  obtain ⟨pos,unit,fee,cl,pl,cu,pu,lo,hi⟩ := donor h hh
  apply (sameLabel inv hi).trans
  apply tail inv below (h-7) (by omega)
  intro next
  exact cheaper h (by omega)

open PureIntegerRelayTail (a B)
theorem pure_price (t n : ℕ) (hn : 20≤n ∨ n=15) (hh : 64≤a t-n) :
    32*W (C (a t-n))<3*W (B t) := by
  let h := a t-n
  have he : h=a t-n := rfl
  have h64 : 64≤h := hh
  have hs : n≤a t := by omega
  have eA : (2:ℕ)^a t=2^n*2^h := power_split hs
  have slope : 32*A h≤3*2^n := by
    rcases phase h with ph|ph|ph|ph|ph|ph
    · have hn' : 20≤n := by unfold a at he;omega
      rw [show A h=8192 by simp [A,ph]]
      exact (by decide : 32*8192≤3*2^20).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn'))
    · have hn' : 25≤n := by unfold a at he;omega
      rw [show A h=786432 by simp [A,ph]]
      exact (by decide : 32*786432≤3*2^25).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn'))
    · have hn' : 24≤n := by unfold a at he;omega
      rw [show A h=196608 by simp [A,ph]]
      exact (by decide : 32*196608≤3*2^24).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn'))
    · have hn' : 23≤n := by unfold a at he;omega
      rw [show A h=786432 by simp [A,ph]]
      exact (by decide : 32*786432≤3*2^23).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn'))
    · have hn' : 22≤n := by unfold a at he;omega
      rw [show A h=196608 by simp [A,ph]]
      exact (by decide : 32*196608≤3*2^22).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn'))
    · have hn' : 15≤n := by unfold a at he;omega
      rw [show A h=3072 by simp [A,ph]]
      exact (by decide : 32*3072≤3*2^15).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn'))

  have Fpos : 2≤F h := by
    rcases phase h with ph|ph|ph|ph|ph|ph <;> simp [F,ph]
  have prod := Nat.mul_le_mul_right (2^h) slope
  have hc : 32*(A h*2^h)≤3*(2:ℕ)^a t := by
    rw [eA]
    calc
      _ = (32*A h)*2^h := by ring
      _ ≤ (3*2^n)*2^h := prod
      _ = _ := by ring
  change 32*W (C h)<3*W (B t)
  have fee : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
  rw [exact_price h h64,fee]
  unfold B
  have enough : F h≤A h*2^h := by
    rcases phase h with ph|ph|ph|ph|ph|ph <;> simp only [F,A,ph] <;> have := Nat.two_pow_pos h <;> omega
  omega

theorem pure_wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (t n : ℕ) (hn : 20≤n ∨ n=15) (hh : 64≤a t-n) (wallet : 3*W (B t)≤32*W X) :
    P (M (a t-n)) ↔ P 1 := by
  apply tail inv below _ (by omega)
  intro _
  have := pure_price t n hn hh
  omega

#print axioms donor
#print axioms exact_price
#print axioms cheaper
#print axioms tail
#print axioms upper_paid
#print axioms pure_price
#print axioms pure_wallet
end CollatzConjecture.UniversalIntegerRelay
