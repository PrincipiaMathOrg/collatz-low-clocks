import Collatz.Community.Ledger.B09DirectRank

/-! A lower direct rank for the odd W caller. Use the first address
of B09Transfer on the whole 227 mod 2187 progression. The two step
counts are fixed, and the other comparisons use just parity.
Only the earlier bottom classes and the three tests of B09DirectRank
at the displayed prices are used. -/
namespace CollatzConjecture.B09OddPrice
open AdjacentSmoothTransport B09BottomDescent B09DirectRank
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-- The first transfer needs only seven trits of W. -/
theorem transfer {H W : ℕ} (paid : Paid P H) (tr : W%2187=227)
    (budget : 1024*W<243*H+383) : P W ↔ P (3*W-1) := by
  obtain ⟨t,rfl⟩ : ∃ t, W=227+2187*t := ⟨W/2187, by omega⟩
  have l := shortcutLabel_add_mul_of_eq (k:=10) (r:=955) (y:=227) (c:=5)
    (β:=9216) (γ:=2187) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=10) (r:=8594) (y:=680) (c:=4)
    (β:=82944) (γ:=6561) (u:=81) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have q := paid (955+9216*t) (by omega) (Or.inl (by omega)) (by omega)
  rw [l,show 9*(955+9216*t)-1=8594+82944*t by omega,r] at q
  rw [show 3*(227+2187*t)-1=680+6561*t by omega]
  exact q

private theorem down {a z : ℕ} (odd : a%2=1) (eq : 4*z=3*a+1) :
    P a ↔ P z :=
  (odd_label inv (y:=2*z) odd (by omega)).trans (double_label inv _)

/-- These two binary branches spend no direct tests. -/
theorem immediate {W : ℕ} (swap : P W ↔ P (3*W-1))
    (shape : W%4=3 ∨ W%8=5) : P (W-1) ↔ P W := by
  rcases shape with a|a
  · rw [show W-1=2*((W-1)/2) by omega,double_label inv]
    refine Iff.trans ?_ swap.symm
    rw [show 3*W-1=2*(2*((3*W-1)/4)) by omega,double_label inv,double_label inv]
    exact odd_label inv (by omega) (by omega)
  rw [show W-1=2*(2*((W-1)/4)) by omega,double_label inv,double_label inv]
  refine (odd_label inv (x:=(W-1)/4) (y:=(3*W+1)/8) (by omega) (by omega)).trans ?_
  symm
  exact (down inv (z:=2*((3*W+1)/8)) (by omega) (by omega)).trans (double_label inv _)

/-- At W=8s+1 the price is paid on s and 3s when s is odd.
For even s, the right arm belongs to the one-mod-nine progression. -/
theorem eighth {H L s : ℕ} (paid : Paid P H) (base : 2048*1100<H)
    (tests : Tests P L) (pos : 4 ≤ s)
    (swap : P (8*s+1) ↔ P (3*(8*s+1)-1))
    (odd : s%2=1 → 111*s+333≤L)
    (even : s%2=0 → 168*(s/2+1)≤L) :
    P (8*s+1-1) ↔ P (8*s+1) := by
  rw [show 8*s+1-1=2*(2*(2*s)) by omega,double_label inv,double_label inv,double_label inv]
  by_cases o : s%2=1
  · have e := odd o
    refine (cover inv paid base tests (n:=s) (by omega) (by omega)).trans ?_
    symm
    refine swap.trans ?_
    rw [show 3*(8*s+1)-1=2*(12*s+1) by omega,double_label inv,
      down inv (a:=12*s+1) (z:=9*s+1) (by omega) (by omega),
      show 9*s+1=2*((9*s+1)/2) by omega,double_label inv,
      ← odd_label inv (x:=3*s) (y:=(9*s+1)/2) (by omega) (by omega)]
    exact cover inv paid base tests (by omega) (by omega)
  have e := even (by omega)
  refine (cover inv paid base tests (n:=s) (by omega) (by omega)).trans ?_
  symm
  rw [down inv (a:=8*s+1) (z:=6*s+1) (by omega) (by omega),
      down inv (a:=6*s+1) (z:=9*(s/2+1)-8) (by omega) (by omega)]
  exact one inv paid base tests (by omega) e

def price (W : ℕ) : ℕ :=
  if W%16=1 then 168*((W-1)/16+1)
  else if W%16=9 then 111*((W-1)/8)+333 else 0

omit inv in
theorem bound (W : ℕ) : price W ≤ 111*((W-1)/8)+333 := by
  unfold price
  split_ifs <;> omega

theorem roll {H W L : ℕ} (paid : Paid P H) (base : 2048*1100<H)
    (tests : Tests P L) (tr : W%2187=227) (odd : W%2=1)
    (budget : 1024*W<243*H+383) (le : price W ≤ L) : P (W-1) ↔ P W := by
  have swap := transfer inv paid tr budget
  have sz : 227≤W := by clear * - tr; omega
  clear tr budget
  by_cases exc : W%8=1
  · obtain ⟨s,rfl⟩ : ∃ s, W=8*s+1 := ⟨W/8,by clear * - exc; omega⟩
    unfold price at le
    apply eighth inv paid base tests (s:=s) (by clear * - sz; omega) swap <;> intro <;> split_ifs at le <;> omega
  exact immediate inv swap (by omega)

/-- Original B09 caller at the lower odd-W price. -/
theorem b09 {j L : ℕ} (paid : Paid P (b9 j)) (large : 7≤j) (even : j%2=0)
    (tests : Tests P L) (le : price (48341+59049*j) ≤ L) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega]
  exact roll inv paid (by unfold b9; omega) tests (by omega) (by omega)
    (by unfold b9; omega) le

#print axioms transfer
#print axioms immediate
#print axioms eighth
#print axioms bound
#print axioms roll
#print axioms b09
end CollatzConjecture.B09OddPrice
