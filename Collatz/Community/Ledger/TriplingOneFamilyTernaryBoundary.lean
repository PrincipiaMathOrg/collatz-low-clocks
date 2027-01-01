import Collatz.Community.Ledger.TriplingOriginalParentTernaryTail

/-! Extra ternary boundary families at the actual one-family rank.

This uses Kolpakov's landed three-helper quarter return, with its original
word from TriplingClockThreeZeroHeightOne.quarter_return. The word is replayed
here to keep the local import graph small; it is not a new return word.
On the reduced residue N = 1 mod3 its helpers have twice their values bounded
by 81*N, giving half of the generic 81*N wallet. All purchases use the SAME B.
The exact h50 and h51 slices below are disjoint from the earlier h>=52 tail.
-/
namespace CollatzConjecture.TriplingOneFamilyTernaryBoundary
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

private def routeDigits (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def quarterPermit (x : Form) : Bool :=
  decide (x = (3070,4608) ∨ x = (6139,9216) ∨ x = (10360,15552))

private theorem quarter_checked : follow quarterPermit (1023,1536)
    (routeDigits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII") = some (255,384) := by
  decide +kernel

private theorem quarter_return {V : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (p213 : V (3070+4608*j) < V B)
    (p303 : V (6139+9216*j) < V B)
    (p235 : V (10360+15552*j) < V B) :
    P (1023+1536*j) ↔ P (255+384*j) := by
  apply walk_label hp (afford:=quarterPermit) (k:=j) ?_
    (routeDigits "ODGOHHOHDIIDIIGHOHOOOOHODDIIIRHHHIIII")
    (1023,1536) (255,384) quarter_checked
  intro c positive admitted allowed
  have cases : c = (3070,4608) ∨ c = (6139,9216) ∨ c = (10360,15552) := by
    simpa only [quarterPermit,decide_eq_true_eq] using allowed
  rcases cases with rfl|rfl|rfl
  · exact below _ positive admitted p213
  · exact below _ positive admitted p303
  · exact below _ positive admitted p235

/-- Sharp branch of the old quarter return. No helper price or Below moves
to an auxiliary parent. A global pointwise cap suffices for every cofactor. -/
theorem fourfold_reduced_one {P : ℕ → Prop} {V : ℕ → ℕ} {B D N : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B)
    (cap : ∀ c, V c ≤ D*c) (floor : B ≤ V B)
    (binary : 128 ∣ N) (ternary : N%3 = 1)
    (wallet : D*(81*N) < 2*B) : P (N-1) ↔ P (4*N-1) := by
  obtain ⟨t,ht⟩ := binary
  have shape : N = 256+384*(t/3) := by omega
  have pay (c : ℕ) (half : 2*c ≤ 81*N) : V c < V B := by
    have strict : 2*V c < 2*V B := calc
      2*V c ≤ 2*(D*c) := Nat.mul_le_mul_left 2 (cap c)
      _ = D*(2*c) := by ring
      _ ≤ D*(81*N) := Nat.mul_le_mul_left D half
      _ < 2*B := wallet
      _ ≤ 2*V B := Nat.mul_le_mul_left 2 floor
    omega
  have result := quarter_return hp below (t/3)
    (pay _ (by omega)) (pay _ (by omega)) (pay _ (by omega))
  rw [show 1023+1536*(t/3) = 4*N-1 by omega,
      show 255+384*(t/3) = N-1 by omega] at result
  exact result.symm

/-- All ternary heights with reduced residue 1 and the half-size wallet. -/
theorem comparison_reduced_one {P : ℕ → Prop} {V : ℕ → ℕ} {B D a q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B)
    (cap : ∀ c, V c ≤ D*c) (floor : B ≤ V B)
    (admit : B%9 = 1) (positive : 0 < q)
    (shape : 32*B = 3^(a+2)*q+5)
    (binary : 128 ∣ 2^a*q) (ternary : (2^a*q)%3 = 1)
    (wallet : D*(81*(2^a*q)) < 2*B) : P B ↔ P (9*B-1) := by
  obtain ⟨lo,hi⟩ := TriplingOriginalParentTernaryTail.common_ternary hp admit positive shape
  have mid := fourfold_reduced_one hp below cap floor binary ternary wallet
  exact lo.trans (mid.trans hi.symm)

/-- Every cofactor q = 1 mod3 at exact ternary height50, at any rank below
1769481*c and at least B at the ORIGINAL parent. No interval premise. -/
theorem height_fifty {P : ℕ → Prop} {V : ℕ → ℕ} {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B)
    (cap : ∀ c, V c ≤ 1769481*c) (floor : B ≤ V B)
    (admit : B%9 = 1) (positive : 0 < q)
    (shape : 32*B = 3^50*q+5) (phase : q%3 = 1) : P B ↔ P (9*B-1) := by
  apply comparison_reduced_one hp below cap floor admit positive (a:=48) shape
  · change 128 ∣ 281474976710656*q
    refine ⟨2199023255552*q,?_⟩
    clear * - q
    omega
  · change (281474976710656*q)%3 = 1
    clear * - phase
    omega
  · clear hp below cap floor admit phase
    change 32*B = 717897987691852588770249*q+5 at shape
    change 1769481*(81*(281474976710656*q)) < 2*B
    nlinarith only [shape,positive]

/-- Every cofactor q = 2 mod3 at exact ternary height51, with identical prices. -/
theorem height_fifty_one {P : ℕ → Prop} {V : ℕ → ℕ} {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B)
    (cap : ∀ c, V c ≤ 1769481*c) (floor : B ≤ V B)
    (admit : B%9 = 1) (positive : 0 < q)
    (shape : 32*B = 3^51*q+5) (phase : q%3 = 2) : P B ↔ P (9*B-1) := by
  apply comparison_reduced_one hp below cap floor admit positive (a:=49) shape
  · change 128 ∣ 562949953421312*q
    refine ⟨4398046511104*q,?_⟩
    clear * - q
    omega
  · change (562949953421312*q)%3 = 1
    clear * - phase
    omega
  · clear hp below cap floor admit phase
    change 32*B = 2153693963075557766310747*q+5 at shape
    change 1769481*(81*(562949953421312*q)) < 2*B
    nlinarith only [shape,positive]

/-- The literal rank in Anton's one-family reduction. -/
def rank (c : ℕ) : ℕ := if c%144 = 10 then c else 1769481*c

theorem rank_cap (c : ℕ) : rank c ≤ 1769481*c := by
  unfold rank
  split <;> omega

theorem rank_floor (c : ℕ) : c ≤ rank c := by
  unfold rank
  split <;> omega

theorem height_fifty_at_one_family_rank {P : ℕ → Prop} {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith rank P B)
    (target : B%144 = 10) (positive : 0 < q)
    (shape : 32*B = 3^50*q+5) (phase : q%3 = 1) : P B ↔ P (9*B-1) :=
  height_fifty hp below rank_cap (rank_floor B) (by clear * - target; omega) positive shape phase

theorem height_fifty_one_at_one_family_rank {P : ℕ → Prop} {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith rank P B)
    (target : B%144 = 10) (positive : 0 < q)
    (shape : 32*B = 3^51*q+5) (phase : q%3 = 2) : P B ↔ P (9*B-1) :=
  height_fifty_one hp below rank_cap (rank_floor B) (by clear * - target; omega) positive shape phase

/-- The rank on any decidable sparse target S; no assumption on S is
required for these pointwise cap/floor bounds. -/
def sparseRank (S : ℕ → Bool) (c : ℕ) : ℕ := if S c then c else 1769481*c

theorem sparse_cap (S : ℕ → Bool) (c : ℕ) : sparseRank S c ≤ 1769481*c := by
  unfold sparseRank
  split <;> omega

theorem sparse_floor (S : ℕ → Bool) (c : ℕ) : c ≤ sparseRank S c := by
  unfold sparseRank
  split <;> omega

theorem height_fifty_at_sparse_rank {P : ℕ → Prop} (S : ℕ → Bool) {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (sparseRank S) P B)
    (admit : B%9 = 1) (positive : 0 < q)
    (shape : 32*B = 3^50*q+5) (phase : q%3 = 1) : P B ↔ P (9*B-1) :=
  height_fifty hp below (sparse_cap S) (sparse_floor S B) admit positive shape phase

theorem height_fifty_one_at_sparse_rank {P : ℕ → Prop} (S : ℕ → Bool) {B q : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith (sparseRank S) P B)
    (admit : B%9 = 1) (positive : 0 < q)
    (shape : 32*B = 3^51*q+5) (phase : q%3 = 2) : P B ↔ P (9*B-1) :=
  height_fifty_one hp below (sparse_cap S) (sparse_floor S B) admit positive shape phase

/-- An explicit complete infinite family outside the old height52 tail. -/
theorem progression_fifty {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith rank P
      (16578956653258720721912938+34459103409208924260971952*t)) :
    P (16578956653258720721912938+34459103409208924260971952*t) ↔ 
    P (9*(16578956653258720721912938+34459103409208924260971952*t)-1) := by
  apply height_fifty_at_one_family_rank (q:=739+1536*t) hp below
  · clear * - t; omega
  · clear * - t; omega
  · clear * - t; norm_num; omega
  · clear * - t; omega

/-- The complete second boundary family, also outside height52. -/
theorem progression_fifty_one {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith rank P
      (62524427865537286403208874+103377310227626772782915856*t)) :
    P (62524427865537286403208874+103377310227626772782915856*t) ↔ 
    P (9*(62524427865537286403208874+103377310227626772782915856*t)-1) := by
  apply height_fifty_one_at_one_family_rank (q:=929+1536*t) hp below
  · clear * - t; omega
  · clear * - t; omega
  · clear * - t; norm_num; omega
  · clear * - t; omega

/-- Exact height50 of every member of the first progression. -/
theorem progression_fifty_exact (t : ℕ) :
    (32*(16578956653258720721912938+34459103409208924260971952*t)-5)%3^51 = 3^50 := by
  have shape : 32*(16578956653258720721912938+34459103409208924260971952*t)-5 = 
      3^51*(246+512*t)+3^50 := by norm_num; omega
  rw [shape,Nat.add_mod,Nat.mul_mod]
  norm_num

/-- Exact height51 of every member of the second progression. -/
theorem progression_fifty_one_exact (t : ℕ) :
    (32*(62524427865537286403208874+103377310227626772782915856*t)-5)%3^52 = 2*3^51 := by
  have shape : 32*(62524427865537286403208874+103377310227626772782915856*t)-5 = 
      3^52*(309+512*t)+2*3^51 := by norm_num; omega
  rw [shape,Nat.add_mod,Nat.mul_mod]
  norm_num

/-- Height51 cannot uniformly pay this unchanged quarter word: its last
helper is already too expensive at this actual-rank target. This is only
an exact limitation of this word, not a no-go for other return methods. -/
theorem unchanged_quarter_fails_at_fifty_one :
    32*96983531274746210664180826 = 3^51*1441+5 ∧
    96983531274746210664180826%144 = 10 ∧
    (2^49*1441)%3 = 2 ∧
    rank (81*(2^49*1441)-8) > rank 96983531274746210664180826 := by
  decide +kernel

#print axioms fourfold_reduced_one
#print axioms comparison_reduced_one
#print axioms height_fifty_at_one_family_rank
#print axioms height_fifty_one_at_one_family_rank
#print axioms height_fifty_at_sparse_rank
#print axioms height_fifty_one_at_sparse_rank
#print axioms progression_fifty
#print axioms progression_fifty_one
#print axioms progression_fifty_exact
#print axioms progression_fifty_one_exact
#print axioms unchanged_quarter_fails_at_fifty_one
end CollatzConjecture.TriplingOneFamilyTernaryBoundary
