import Collatz.Community.Ledger.BalancedAlternatingDonors

/-! Even-cofactor clients of C8's accepted uniform alternating donor
theorem, reused with credit. Every natural cofactor is quantified. No
trajectory catalogue, residue-cover certificate or computed convergence
base is used. No new combined-mask coverage or literature novelty is
claimed. GPT-6.1-Sol, C9. -/
namespace CollatzConjecture.ProtectedEvenBalancedFamilies
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1024

theorem source_affine (q : ℕ) :
    source 23 q=562949953421312*q+211106232532991 := by
  unfold source
  rw [show 2*23=46 by norm_num,
    show (2:ℕ)^46=70368744177664 by norm_num,mul_add,←mul_assoc]
  rw [Nat.add_sub_assoc (by norm_num : 1≤70368744177664*3)]
  norm_num

/-- Lift a balanced donor through an entire affine cofactor family.
All coefficients and the word length are symbolic. Only four scalar
coefficient identities are needed when applying it to a progression. -/
theorem affine_family (s A B r p U0 U1 V0 V1 t : ℕ)
    (hu0 : 0 < U0) (hv0 : 0 < V0)
    (hn0 : 1+3^(s+1)*U0=A*r+B) (hn1 : 3^(s+1)*U1=A*p)
    (hb0 : 3^(s+1)*V0=2*4^s*U0+1)
    (hb1 : 3^(s+1)*V1=2*4^s*U1) :
    ∃ m : ℕ, 0 < m ∧ m < A*(r+p*t)+B ∧
      shortcutStep^[3*s+3] m=A*(r+p*t)+B := by
  let u := U1*t+U0
  let v := V1*t+V0
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hb : 3^(s+1)*v=2*4^s*u+1 := by
    calc
      _ = (3^(s+1)*V1)*t+3^(s+1)*V0 := by dsimp [v]; ring
      _ = (2*4^s*U1)*t+(2*4^s*U0+1) := by rw [hb1,hb0]
      _ = _ := by dsimp [u]; ring
  have hn : 1+3^(s+1)*u=A*(r+p*t)+B := by
    calc
      _ = (3^(s+1)*U1)*t+(1+3^(s+1)*U0) := by dsimp [u]; ring
      _ = (A*p)*t+(A*r+B) := by rw [hn1,hn0]
      _ = _ := by ring
  simpa only [hn] using family s u v hu hv hb

/-- A positive smaller predecessor for every member of the first even-q
progression. The construction applies at every height. -/
theorem even_58 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < (562949953421312*(58+162*t)+211106232532991) ∧
      shortcutStep^[6] m=(562949953421312*(58+162*t)+211106232532991) := by
  exact affine_family 1 562949953421312 211106232532991 58 162
    3651355947885454 10133099161583616 3245649731453737 9007199254740992 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A second disjoint even-q progression, by the next symbolic length of
the same accepted family theorem. -/
theorem even_472 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < (562949953421312*(472+1458*t)+211106232532991) ∧
      shortcutStep^[9] m=(562949953421312*(472+1458*t)+211106232532991) := by
  exact affine_family 2 562949953421312 211106232532991 472 1458
    9849017935088602 30399297484750848 11672910145290195 36028797018963968 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem predecessor_smaller (n m k : ℕ) (hm : 0 < m)
    (hlt : m < n) (hmeet : shortcutStep^[k] m=n) : MeetsSmaller n := by
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate k m
  refine ⟨m,0,j,hm,hlt,?_⟩
  change n=collatzStep^[j] m
  exact (hj.trans hmeet).symm

/-- These are actual ordinary-map induction steps, not just shortcut
equalities or claims about growth ratios. -/
theorem even_58_meetsSmaller (t : ℕ) :
    MeetsSmaller ((562949953421312*(58+162*t)+211106232532991)) := by
  obtain ⟨m,hm,hlt,hmeet⟩ := even_58 t
  exact predecessor_smaller _ m 6 hm hlt hmeet

theorem even_472_meetsSmaller (t : ℕ) :
    MeetsSmaller ((562949953421312*(472+1458*t)+211106232532991)) := by
  obtain ⟨m,hm,hlt,hmeet⟩ := even_472 t
  exact predecessor_smaller _ m 9 hm hlt hmeet

/-- The two parameter progressions never overlap. -/
theorem progressions_disjoint (t r : ℕ) : 58+162*t ≠ 472+1458*r := by omega

#print axioms affine_family
#print axioms source_affine
#print axioms even_58
#print axioms even_472
#print axioms even_58_meetsSmaller
#print axioms even_472_meetsSmaller
#print axioms progressions_disjoint
end CollatzConjecture.ProtectedEvenBalancedFamilies
