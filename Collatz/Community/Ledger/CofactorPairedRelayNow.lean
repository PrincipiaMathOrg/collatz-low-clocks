import Collatz.Community.Ledger.CofactorIntegerRelayNow

namespace CollatzConjecture.CofactorPairedRelayNow
open Function TriplingNineStackedThree
open UniversalIntegerRelay (A F W)
open CofactorIntegerRelayNow (M C donor exact_price cheaper label_edge tower)
open private affine power_split sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private theorem phases (n : ℕ) : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega

/-- Unlike the -7 relay, these strict price comparisons are purely
arithmetic and require no cofactor terminal orbit assumption. -/
theorem cheaper6 (c s h : ℕ) (hc : 0<c) (hh : 70≤h)
    (phase : c%9=(2:ℕ)^s%9) : W (C c s (h-6))<W (C c s h) := by
  rw [exact_price c s (h-6) (by omega) phase,exact_price c s h (by omega) phase]
  have hp : c*2^h=64*(c*2^(h-6)) := by
    rw [power_split (by omega : 6≤h)]
    ring
  have hpos : 0<c*2^(h-6) := Nat.mul_pos hc (Nat.two_pow_pos _)
  have hphase : (h-6+s)%6=(h+s)%6 := by omega
  rw [hp]
  rcases phases (h+s) with ph|ph|ph|ph|ph|ph <;>
    simp only [A,F,hphase,ph] <;> omega

theorem cheaper8 (c s h : ℕ) (hc : 0<c) (hh : 72≤h)
    (phase : c%9=(2:ℕ)^s%9) : W (C c s (h-8))<W (C c s h) := by
  rw [exact_price c s (h-8) (by omega) phase,exact_price c s h (by omega) phase]
  have hp : c*2^h=256*(c*2^(h-8)) := by
    rw [power_split (by omega : 8≤h)]
    ring
  have hpos : 0<c*2^(h-8) := Nat.mul_pos hc (Nat.two_pow_pos _)
  rw [hp]
  rcases phases (h+s) with ph|ph|ph|ph|ph|ph
  · have ph' : (h-8+s)%6=4 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-8+s)%6=5 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-8+s)%6=0 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-8+s)%6=1 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-8+s)%6=2 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-8+s)%6=3 := by omega
    simp only [A,F,ph,ph']
    omega

theorem adjacent_two (c h : ℕ) (ph : (c*3^h)%4=3) :
    shortcutStep^[2] (c*3^h-1)=shortcutStep^[2] (c*3^(h+1)-1) := by
  let z := c*3^h/4
  have hz : c*3^h=3+4*z := by
    dsimp [z]
    omega
  have e0 : c*3^h-1=2+2^2*(1*z) := by rw [hz];omega
  have e1 : c*3^(h+1)-1=8+2^2*(3*z) := by
    rw [pow_succ,←mul_assoc,hz]
    omega
  rw [e0,e1,affine 2 2 1 2 3 (by decide +kernel) (by decide +kernel) z,
    affine 2 8 3 2 3 (by decide +kernel) (by decide +kernel) z]

private theorem mod4 (e : ℕ) : (3:ℕ)^e%4=3^(e%2)%4 := by
  have h : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
  have hm := h.pow (e/2)
  have ee : e=e%2+2*(e/2) := by omega
  have z : (3:ℕ)^e ≡ 3^(e%2) [MOD 4] := by
    conv_lhs => rw [ee,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using hm.mul_left (3^(e%2))
  exact z

def base (c : ℕ) := if c%4=1 then 64 else 65
def rep (c n : ℕ) := base c+2*n

private theorem base_floor (c : ℕ) : 64≤base c := by
  unfold base
  split <;> omega

private theorem rep_floor (c n : ℕ) : 64+2*n≤rep c n := by
  have := base_floor c
  unfold rep
  omega

theorem pair_adj {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (c n : ℕ) (hc : 0<c) (odd : c%2=1) :
    P (M c (rep c n-1)) ↔ P (M c (rep c n)) := by
  let e := rep c n
  have ef : 64≤e := by have := rep_floor c n;dsimp [e];omega
  have ph : (c*3^(e-1))%4=3 := by
    rw [Nat.mul_mod,mod4]
    by_cases cc : c%4=1
    · have parity : (e-1)%2=1 := by dsimp [e,rep,base];rw [if_pos cc];omega
      rw [parity,cc]
      decide
    · have cc' : c%4=3 := by omega
      have parity : (e-1)%2=0 := by dsimp [e,rep,base];rw [if_neg cc];omega
      rw [parity,cc']
      decide
  have met := adjacent_two c (e-1) ph
  rw [show e-1+1=e by omega] at met
  exact (sameLabel inv (j:=0) (tower c (e-1) hc)).trans
    ((sameLabel inv met).trans ((sameLabel inv (j:=0) (tower c e hc)).symm))

def PairPaid (c s n X : ℕ) : Prop :=
  W (C c s (rep c n-1))<W X ∧ W (C c s (rep c n))<W X

theorem step6 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s n : ℕ) (hc : 0<c) (odd : c%2=1) (phase : c%9=(2:ℕ)^s%9)
    (hn : 3≤n) (cash : PairPaid c s n X) :
    (P (M c (rep c n)) ↔ P (M c (rep c (n-3)))) ∧
      (1≤n-3 → PairPaid c s (n-3) X) := by
  let e := rep c n
  have ef : 70≤e := by have := rep_floor c n;dsimp [e];omega
  have he : rep c (n-3)=e-6 := by dsimp [e,rep];omega
  have h1 : rep c (n-3)-1=e-7 := by omega
  have edge := label_edge inv below c s e (by omega) phase cash.2
  have adj := pair_adj inv c (n-3) hc odd
  rw [h1,he] at adj
  refine ⟨by rw [he];exact edge.trans adj,?_⟩
  intro more
  have hge : 71≤e := by have := rep_floor c n;dsimp [e];omega
  unfold PairPaid
  rw [h1,he]
  have h7 : e-1-6=e-7 := by omega
  have low := cheaper6 c s (e-1) hc (by omega) phase
  rw [h7] at low
  exact ⟨low.trans cash.1,(cheaper6 c s e hc ef phase).trans cash.2⟩

theorem step8 {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s n : ℕ) (hc : 0<c) (odd : c%2=1) (phase : c%9=(2:ℕ)^s%9)
    (hn : 4≤n) (cash : PairPaid c s n X) :
    (P (M c (rep c n)) ↔ P (M c (rep c (n-4)))) ∧
      (1≤n-4 → PairPaid c s (n-4) X) := by
  let e := rep c n
  have ef : 72≤e := by have := rep_floor c n;dsimp [e];omega
  have he : rep c (n-4)=e-8 := by dsimp [e,rep];omega
  have h1 : rep c (n-4)-1=e-9 := by omega
  have edge := label_edge inv below c s (e-1) (by omega) phase cash.1
  have adj := pair_adj inv c n hc odd
  rw [show e-1-7=e-8 by omega] at edge
  refine ⟨by rw [he];exact adj.symm.trans edge,?_⟩
  intro more
  have hge : 73≤e := by have := rep_floor c n;dsimp [e];omega
  unfold PairPaid
  rw [h1,he]
  have h7 : e-1-8=e-9 := by omega
  have low := cheaper8 c s (e-1) hc (by omega) phase
  rw [h7] at low
  exact ⟨low.trans cash.1,(cheaper8 c s e hc ef phase).trans cash.2⟩

/-- Every n>=6 is in 3N+4N. Two bases use 6,8, and the next
uses 8,8; larger n uses the 6 step inductively. -/
theorem paired_tail {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s n : ℕ) (hc : 0<c) (odd : c%2=1) (phase : c%9=(2:ℕ)^s%9)
    (hn : 6≤n) (cash : PairPaid c s n X) :
    P (M c (rep c n)) ↔ P (M c (rep c 0)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases big : 9≤n
    · obtain ⟨edge,next⟩ := step6 inv below c s n hc odd phase (by omega) cash
      exact edge.trans (ih (n-3) (by omega) (by omega) (next (by omega)))
    · have small : n=6 ∨ n=7 ∨ n=8 := by omega
      rcases small with rfl|rfl|rfl
      · obtain ⟨edge,next⟩ := step6 inv below c s 6 hc odd phase (by decide) cash
        obtain ⟨last,_⟩ := step6 inv below c s 3 hc odd phase (by decide) (next (by decide))
        exact edge.trans last
      · obtain ⟨edge,next⟩ := step6 inv below c s 7 hc odd phase (by decide) cash
        obtain ⟨last,_⟩ := step8 inv below c s 4 hc odd phase (by decide) (next (by decide))
        exact edge.trans last
      · obtain ⟨edge,next⟩ := step8 inv below c s 8 hc odd phase (by decide) cash
        obtain ⟨last,_⟩ := step8 inv below c s 4 hc odd phase (by decide) (next (by decide))
        exact edge.trans last

/-- The two starting pair prices need not both be affordable:
the first forced -7 move buys the whole next pair strictly cheaper.
At n>=10 both starting members can reach the same base. -/
theorem single_tail {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s n h : ℕ) (hc : 0<c) (odd : c%2=1) (phase : c%9=(2:ℕ)^s%9)
    (hn : 10≤n) (member : h=rep c n ∨ h=rep c n-1)
    (cash : W (C c s h)<W X) :
    P (M c h) ↔ P (M c (rep c 0)) := by
  let e := rep c n
  have ef : 84≤e := by have := rep_floor c n;dsimp [e];omega
  rcases member with rfl|rfl
  · have he : rep c (n-3)=e-6 := by dsimp [e,rep];omega
    have h1 : rep c (n-3)-1=e-7 := by omega
    have edge := label_edge inv below c s e (by omega) phase cash
    have adj := pair_adj inv c (n-3) hc odd
    rw [h1] at adj
    have next : PairPaid c s (n-3) X := by
      unfold PairPaid
      rw [h1,he]
      exact ⟨(cheaper c s e hc (by omega) phase).trans cash,
        (cheaper6 c s e hc (by omega) phase).trans cash⟩
    exact edge.trans (adj.trans (paired_tail inv below c s (n-3) hc odd phase (by omega) next))
  · have he : rep c (n-4)=e-8 := by dsimp [e,rep];omega
    have h1 : rep c (n-4)-1=e-9 := by omega
    have edge := label_edge inv below c s (e-1) (by omega) phase cash
    rw [show e-1-7=e-8 by omega,←he] at edge
    have next : PairPaid c s (n-4) X := by
      unfold PairPaid
      rw [h1,he]
      have low := cheaper8 c s (e-1) hc (by omega) phase
      rw [show e-1-8=e-9 by omega] at low
      have hi := cheaper c s (e-1) hc (by omega) phase
      rw [show e-1-7=e-8 by omega] at hi
      exact ⟨low.trans cash,hi.trans cash⟩
    exact edge.trans (paired_tail inv below c s (n-4) hc odd phase (by omega) next)

/-- Two actual prepared contacts of the SAME arbitrary cofactor now
need only one affordable initial donor each, not terminal convergence. -/
theorem single_contact_bridge {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s nL nU hL hU L U i j k l : ℕ)
    (hc : 0<c) (odd : c%2=1) (phase : c%9=(2:ℕ)^s%9)
    (nl : 10≤nL) (nu : 10≤nU)
    (ml : hL=rep c nL ∨ hL=rep c nL-1)
    (mu : hU=rep c nU ∨ hU=rep c nU-1)
    (cl : W (C c s hL)<W X) (cu : W (C c s hU)<W X)
    (lo : shortcutStep^[i] L=shortcutStep^[j] (c*3^hL-1))
    (hi : shortcutStep^[k] U=shortcutStep^[l] (c*3^hU-1)) :
    P L ↔ P U := by
  have ll := (sameLabel inv lo).trans ((sameLabel inv (j:=0) (tower c hL hc)).symm.trans
    (single_tail inv below c s nL hL hc odd phase nl ml cl))
  have uu := (sameLabel inv hi).trans ((sameLabel inv (j:=0) (tower c hU hc)).symm.trans
    (single_tail inv below c s nU hU hc odd phase nu mu cu))
  exact ll.trans uu.symm

#print axioms cheaper6
#print axioms cheaper8
#print axioms adjacent_two
#print axioms pair_adj
#print axioms step6
#print axioms step8
#print axioms paired_tail
#print axioms single_tail
#print axioms single_contact_bridge
end CollatzConjecture.CofactorPairedRelayNow
