import Collatz.Ledger.PowerPairedTariffCut
import Collatz.Ledger.PowerPairedTariff11
import Collatz.Ledger.PowerPairedTariff12

/-!
# Opposite terminal digit of the least missing middle

At 4w+1 = 3^(k+1)D the unpaid arm is n=2^(k+2)D−1.
Its lower neighbour and triple are both paid, including k=0.
If the terminal trit makes n a multiple of three, its third has
the label of D. Two full ternary covers buy n at k=11 and k=12.
The resulting exclusion at 3^12 does not require an exact valuation.
-/
namespace CollatzConjecture.PowerPairedOpposite
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerShortWitness (Missing)
open PowerPairedHeight (Early)
open PowerPairedSlide (half)
open PowerPairedThird (Small Tree arms deep bound)
open PowerPairedTariff (Context row11 row12 use_row)
open PowerPairedLists (Cross)
open PowerAdjacentRules (Slot)
set_option maxHeartbeats 1250000
set_option maxRecDepth 72000

variable {P : ℕ → Prop} {m w n H k D d b a y x z u c e f : ℕ}
  {t : Slot → ℕ}

theorem signs (i : Inv P) (g : Missing P w) (z : w+1=3*H)
    (q : 4*H=3^k*D+1) (v : n+1=4*(2^k*D)) :
    P (n/2) ∧ ¬P n ∧ ¬P (2*n+1) ∧ P (3*n) := by
  have pos : 0<D := by
    by_contra! h
    rw [show D=0 by omega,mul_zero] at q
    omega
  obtain ⟨p,r⟩:=arms i z q pos
  rw [show 4*(2^k*D)-1=n by omega] at p
  rw [show 2*(2^k*D)-1=n/2 by omega] at r
  have l:=r.mpr g.start
  have neg : ¬P n := fun b => g.middle (p.mp b)
  refine ⟨l,neg,?_,?_⟩
  · rcases PowerSixTriple.triple i (m:=n) (by omega) with h|h
    · exact (neg (h.mpr l)).elim
    exact fun h' => neg (h.mpr h')
  cases k with
  | zero =>
    simp only [pow_zero,one_mul] at q v
    apply (turn i (y:=2*(12*w+1)) (by omega) (by omega)).mpr
    apply (half i (n:=12*w+1) rfl).mpr
    rw [show 12*w+1=1+4*(3*w) by omega]
    apply (PowerRayUniversal.two i _).mpr
    rw [show 1+3*(3*w)=1+9*w by omega]
    exact (PowerPairedThird.odd_price i g.odd).mpr g.last
  | succ j =>
    rw [pow_succ',mul_assoc] at v
    apply (PowerTriplingBand.seven i (by omega)).mpr
    exact (turn i (by omega) (by omega)).mp l

theorem extract (i : Inv P) (g : Missing P w) (z : w+1=3*H)
    (q : 4*H=3^k*D+1) (v : (2^k*D)%3=1) :
    ∃ s, s%2=1 ∧ 3*s+1=4*(2^k*D) ∧ (P s ↔ P D) ∧
      P (3*s/2) ∧ ¬P (3*s) ∧ ¬P (6*s+1) ∧ P (9*s) := by
  obtain ⟨s,h⟩ : ∃ s, 3*s+1=4*(2^k*D) := ⟨(4*(2^k*D)-1)/3,by omega⟩
  obtain ⟨l,b,p,a⟩:=signs i g z q h
  refine ⟨s,by omega,h,?_,l,b,?_,?_⟩
  · apply (turn i (y:=2*(2^k*D)) (by omega) (by omega)).trans
    exact (half i rfl).trans (Row314TowerZero.zero_line i k D)
  · rwa [show 6*s+1=2*(3*s)+1 by omega]
  · rwa [show 9*s=3*(3*s) by omega]

theorem eleven (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : 4*H=3^11*D+1) (r : D%3≠0) : False := by
  have o:=g.odd
  by_cases t : D%3=1
  · have k:=deep i h l g z q (by rw [Nat.mul_mod];norm_num [t])
    exact (by decide : ¬11≤2) k
  have v : D%3=2 := by clear q z;omega
  have b₀ : D%8=5 := by
    have az : 4*w+1=3^12*D := by linarith only [z,q]
    have b₁ : (4*w+1)%8=5 := by clear az q z;omega
    rw [az,Nat.mul_mod] at b₁
    norm_num at b₁
    exact b₁
  obtain ⟨j,hj⟩ : ∃ j, D=24*j+5 := ⟨D/24,by clear q z;omega⟩
  obtain ⟨s,u,p,_,_,a,_⟩:=extract i g z q (by rw [Nat.mul_mod];norm_num [v])
  have y : 81*w≤2048*m+1407 := by
    have y:=bound i h l g
    unfold PowerPairedClearance.Bound at y
    clear q hj z p
    omega
  have aj : 3*s=196608*j+40959 := by linarith only [hj,p]
  have bj : w=3188646*j+664301 := by linarith only [hj,q,z]
  exact a (use_row row11 j aj bj ⟨i,h,l,g,s,rfl,u,
    by linarith only [aj,bj,y,Nat.zero_le j],by linarith only [aj,bj,Nat.zero_le j]⟩)

theorem twelve (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : 4*H=3^12*D+1) (r : D%3≠0) : False := by
  have o:=g.odd
  by_cases t : D%3=2
  · have k:=deep i h l g z q (by rw [Nat.mul_mod];norm_num [t])
    exact (by decide : ¬12≤2) k
  have v : D%3=1 := by clear q z;omega
  have b₀ : D%8=7 := by
    have az : 4*w+1=3^13*D := by linarith only [z,q]
    have b₁ : (4*w+1)%8=5 := by clear az q z;omega
    rw [az,Nat.mul_mod] at b₁
    norm_num at b₁
    clear az q z
    omega
  obtain ⟨j,hj⟩ : ∃ j, D=24*j+7 := ⟨D/24,by clear q z;omega⟩
  obtain ⟨s,u,p,_,_,a,_⟩:=extract i g z q (by rw [Nat.mul_mod];norm_num [v])
  have y : 81*w≤2048*m+1407 := by
    have y:=bound i h l g
    unfold PowerPairedClearance.Bound at y
    clear q hj z p
    omega
  have aj : 3*s=393216*j+114687 := by linarith only [hj,p]
  have bj : w=9565938*j+2790065 := by linarith only [hj,q,z]
  exact a (use_row row12 j aj bj ⟨i,h,l,g,s,rfl,u,
    by linarith only [aj,bj,y,Nat.zero_le j],by linarith only [aj,bj,Nat.zero_le j]⟩)

theorem limit (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w) :
    ¬3^12 ∣ 4*w+1 := by
  rintro ⟨D,q⟩
  have a : (4*w+1)%3=0 := by rw [q,Nat.mul_mod];norm_num
  obtain ⟨H,z⟩ : ∃ H, w+1=3*H := ⟨(w+1)/3,by clear q;omega⟩
  by_cases r : D%3=0
  · obtain ⟨v,hv⟩ : ∃ v, D=3*v := ⟨D/3,by clear q z;omega⟩
    by_cases t : v%3=0
    · obtain ⟨V,hV⟩ : ∃ V, v=3*V := ⟨v/3,by clear q z;omega⟩
      have b : 81*w≤2048*m+1407 := by
        have b:=bound i h l g
        unfold PowerPairedClearance.Bound at b
        clear q z hv hV
        omega
      have pos : 0<V := by linarith only [q,hv,hV,Nat.zero_le w]
      have arm:=arms i z (k:=13) (D:=V) (by linarith only [q,hv,hV,z]) pos
      apply g.middle
      apply arm.1.mp
      have e : 4*(2^13*V)-1+1=32768*V := by clear q hv hV z;norm_num;omega
      apply h.earlier
      · linarith only [e,pos]
      · linarith only [e,pos,b,q,hv,hV]
    exact twelve i h l g z (D:=v) (by linarith only [q,z,hv]) t
  exact eleven i h l g z (D:=D) (by linarith only [q,z]) r

theorem tree (hi : 1 < m) (o : w%2=1) (q : 3^12 ∣ 4*w+1) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have h:=PowerPairedThird.minfail hi no
  have g : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  exact limit PowerPairedThird.inv h PowerPairedThird.early g q

#print axioms signs
#print axioms extract
#print axioms eleven
#print axioms twelve
#print axioms limit
#print axioms tree
end CollatzConjecture.PowerPairedOpposite
