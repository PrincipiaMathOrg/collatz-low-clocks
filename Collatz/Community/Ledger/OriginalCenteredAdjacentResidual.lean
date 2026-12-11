import Collatz.Community.Ledger.ForwardLinkOnEGFour
import Collatz.Community.Ledger.OriginalCenteredReturnWitness

/-! # A decreasing return inside the adjacent-link residual

At twice a centered index the relevant tips are `8u-1` and `16u-1`.
Their common clock shift preserves offset-one nonmeeting. The child stays
in the published domain exactly when the cofactor avoids 2 modulo 3.
-/
namespace CollatzConjecture.OriginalCenteredAdjacentResidual

open Function
open ForwardLinkOnEG (EG G)
open OriginalCenteredPairAndTowerReturn
open OriginalCenteredReturnWitness (index)
open private seed_values from Collatz.Community.Ledger.OriginalCenteredReturnWitness
open private combine from Collatz.Community.Ledger.OriginalCenteredPairAndTowerReturn

set_option Elab.async false
set_option maxRecDepth 12000

local notation "T" => shortcutStep

/-- The published domain of the adjacent-link rule. -/
def Previous (w : ℕ) : Prop := EG w ∧ 4 ∣ w

/-- These centered returns have a child in the same published domain. -/
def Centered (w : ℕ) : Prop := ∃ k, 0 < k ∧ k % 3 ≠ 2 ∧ w = 2 * label 9 k

def Residual (w : ℕ) : Prop := Previous w ∧ ¬ Centered w

private def Apart (u : ℕ) : Prop := ∀ t, T^[t] (8*u-1) ≠ T^[t+1] (16*u-1)

private theorem commute (i j x : ℕ) : T^[i] (T^[j] x)=T^[j] (T^[i] x) := by
  rw [←iterate_add_apply T i j, ←iterate_add_apply T j i, Nat.add_comm i j]

private theorem tail (u d : ℕ) : Apart u ↔
    ∀ t, T^[t] (T^[d] (8*u-1)) ≠ T^[t+1] (T^[d] (16*u-1)) := by
  constructor
  · intro h t hit
    apply h (t+d)
    rw [iterate_add_apply T t d, show t+d+1=(t+1)+d by omega,
      iterate_add_apply T (t+1) d]
    exact hit
  · intro h t hit
    apply h t
    exact (commute t d _).trans ((congrArg (T^[d]) hit).trans (commute d (t+1) _))

private theorem return_apart {u v d : ℕ} (h : Return u v d) : Apart u ↔ Apart v := by
  rw [tail u 73, tail v (73+d)]
  have lo : T^[73] (8*u-1) = T^[73+d] (8*v-1) := h .adjacent
  have hi : T^[73] (16*u-1) = T^[73+d] (16*v-1) := h .sixteen
  rw [lo,hi]

/-- Both implications transport under the same ordinary two-row return. -/
theorem return_link {u v d : ℕ} (h : Return u v d) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (T n)) : G P (2*u) ↔ G P (2*v) := by
  unfold G
  rw [show 4*(2*u)=8*u by omega, show 8*(2*u)=16*u by omega,
      show 4*(2*v)=8*v by omega, show 8*(2*v)=16*v by omega]
  have lo : P (8*u-1) ↔ P (8*v-1) := h.labels inv .adjacent
  have hi : P (16*u-1) ↔ P (16*v-1) := h.labels inv .sixteen
  exact imp_congr lo hi

private theorem member {u : ℕ} (phase : u%16=10) (unit : ¬3∣u) (apart : Apart u) :
    Previous (2*u) := by
  refine ⟨⟨by omega, by omega, ⟨2,u/2,by omega,?_,?_⟩,?_⟩, by omega⟩
  · norm_num
    omega
  · norm_num
    omega
  · rw [show 4*(2*u)=8*u by omega, show 8*(2*u)=16*u by omega]
    exact apart

private theorem small_remainders {u k : ℕ} (binary : (u%16+6)%16=0)
    (ternary : (u%3+2)%3=k%3) : u%16=10 ∧ (3∣u ↔ k%3=2) := by omega

private theorem digits {k : ℕ} (pos : 0<k) :
    label 8 k%16=10 ∧ (3∣label 8 k ↔ k%3=2) ∧ label 8 k<label 9 k := by
  have depth : center ≤ 8*stride*k :=
    (by decide : center ≤ 8*stride).trans (Nat.le_mul_of_pos_right _ pos)
  have balance : label 8 k+center=8*stride*k := Nat.sub_add_cancel depth
  have remainder (m : ℕ) :
      (label 8 k%m+center%m)%m=((8*stride%m)*(k%m))%m := by
    rw [←Nat.add_mod, balance, Nat.mul_mod (8*stride) k]
  have binary : (label 8 k%16+6)%16=0 := by
    calc _ = (0*(k%16))%16 := remainder 16
         _ = 0 := by simp
  have ternary : (label 8 k%3+2)%3=k%3 := by
    calc _ = (1*(k%3))%3 := remainder 3
         _ = k%3 := by simp
  have smaller : label 8 k<label 9 k :=
    Nat.sub_lt_sub_right depth (Nat.mul_lt_mul_of_pos_right (by decide : 8*stride<9*stride) pos)
  have small:=small_remainders binary ternary
  exact ⟨small.1,small.2,smaller⟩

/-- For an admissible parent, this is the exact modular condition for its
centered child to remain admissible. -/
theorem child_iff {k : ℕ} (pos : 0<k) (parent : Previous (2*label 9 k)) :
    Previous (2*label 8 k) ↔ k%3≠2 := by
  obtain ⟨phase,unit,_⟩:=digits pos
  constructor
  · intro child bad
    exact child.1.2.1 (dvd_mul_of_dvd_right (unit.mpr bad) 2)
  · intro good
    have apart : Apart (label 9 k) := by
      have hp := parent.1.2.2.2
      rw [show 4*(2*label 9 k)=8*label 9 k by omega,
        show 8*(2*label 9 k)=16*label 9 k by omega] at hp
      exact hp
    exact member phase (fun h => good (unit.mp h)) ((return_apart (one pos)).mp apart)

/-- Strong induction uses only strictly smaller members of the published domain. -/
theorem links_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) :
    (∀ w, EG w → 4∣w → G P w) ↔ ∀ w, Residual w → G P w := by
  constructor
  · exact fun all w h => all w h.1.1 h.1.2
  · intro rule w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro eg four
      by_cases here : Centered w
      · obtain ⟨k,pos,good,outer⟩:=here
        have parent : Previous (2*label 9 k) := outer ▸ (show Previous w from ⟨eg,four⟩)
        have child := (child_iff pos parent).mpr good
        have less : 2*label 8 k<w := by
          rw [outer]
          exact Nat.mul_lt_mul_of_pos_left (digits pos).2.2 (by decide)
        rw [outer]
        exact (return_link (one pos) inv).mpr (ih _ less child.1 child.2)
      · exact rule w ⟨⟨eg,four⟩,here⟩

theorem collatz_iff :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ w, Residual w → G ReachesOne w :=
  ForwardLinkOnEGFour.collatz_iff_link_on_EG_four.trans
    (links_iff TowerJumpLevelFour.reaches_invariant)

/-- All 129 named indices belong to the public residual before the deletion. -/
theorem previous_index {h : ℕ} (inside : h≤128) : Previous (2*index h) := by
  have cls : index h%144=10 :=
    profile (q:=8^h*9^(128-h)) (by positivity) (by decide : 0<153) (by decide)
  exact member (by omega) (by omega) (OriginalCenteredReturnWitness.adjacent_unmerged inside)

private theorem edge {h : ℕ} (early : h<128) :
    ∃ k, 0<k ∧ 9∣k ∧ index h=label 9 k ∧ index (h+1)=label 8 k := by
  let q:=8^h*9^(127-h)
  have qp : 0<q := by dsimp only [q]; positivity
  refine ⟨q*153,by positivity,⟨q*17,by ring⟩,?_,?_⟩
  · unfold index
    rw [←combine 9 q 153, show 128-h=(127-h)+1 by omega, pow_succ]
    exact congrArg (fun z => label z 153) (by dsimp only [q];ring)
  · unfold index
    rw [←combine 8 q 153, show 128-(h+1)=127-h by omega, pow_succ]
    exact congrArg (fun z => label z 153) (by dsimp only [q];ring)

/-- Each of the 128 deletions has a strictly smaller admissible successor
with exactly the same adjacent-link obligation for every invariant label. -/
theorem removes {h : ℕ} (early : h<128) :
    Previous (2*index h) ∧ ¬Residual (2*index h) ∧ Previous (2*index (h+1)) ∧
      2*index (h+1)<2*index h ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (T n)) → (G P (2*index h) ↔ G P (2*index (h+1))) := by
  obtain ⟨k,pos,nine,parent,child⟩:=edge early
  refine ⟨previous_index early.le, ?_, previous_index (by omega), ?_, ?_⟩
  · exact fun hres => hres.2 ⟨k,pos,by omega,congrArg (2*·) parent⟩
  · rw [parent,child]
    have := (digits pos).2.2
    omega
  · intro P inv
    rw [parent,child]
    exact return_link (one pos) inv

/-- The examples are in `EG` because they never meet at offset one.
At the equal clock displayed here the adjacent tips both reach 2. -/
theorem synchronous_index {h : ℕ} (inside : h≤128) :
    T^[2622+3*h] (4*(2*index h)-1)=T^[2622+3*h] (8*(2*index h)-1) := by
  obtain ⟨_,_,_,_,low,high⟩:=seed_values
  have chain:=OriginalCenteredReturnWitness.chain inside
  have left:=(OriginalCenteredReturnWitness.advance chain .adjacent (by decide : 73≤2621)).symm.trans low
  have right:=(OriginalCenteredReturnWitness.advance chain .sixteen (by decide : 73≤2622)).symm.trans high
  rw [show 4*(2*index h)=8*index h by omega, show 8*(2*index h)=16*index h by omega]
  change T^[2622+3*h] (tip .adjacent (index h))=T^[2622+3*h] (tip .sixteen (index h))
  rw [right,show 2622+3*h=(2621+3*h)+1 by omega,iterate_succ_apply',left]
  decide

theorem paid_index {h : ℕ} (inside : h≤128) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (T n)) :
    G P (2*index h) := by
  intro atLow
  have low : P (T^[2622+3*h] (4*(2*index h)-1)) :=
    (OneFamilyChainEndToEnd.label_iterate inv _ _).mp atLow
  rw [synchronous_index inside] at low
  exact (OneFamilyChainEndToEnd.label_iterate inv _ _).mpr low

/-- The last named parent remains after this particular deletion. Its
unique cofactor is 2 modulo 3, so its immediate child leaves the public domain. -/
theorem terminal_remains : Residual (2*index 128) := by
  refine ⟨previous_index le_rfl,?_⟩
  rintro ⟨k,pos,good,eqn⟩
  have final : index 128=label 9 (8^128*17) := by decide +kernel
  have same : label 9 k=label 9 (8^128*17) := by omega
  have p:=positive (q:=9) (by decide) pos
  have q:=positive (q:=9) (w:=8^128*17) (by decide) (by decide +kernel)
  dsimp only [label,stride,center] at same p q
  have eqk : k=8^128*17 := by omega
  apply good
  rw [eqk]
  decide +kernel

#print axioms paid_index
#print axioms terminal_remains
#print axioms child_iff
#print axioms collatz_iff
#print axioms removes
end CollatzConjecture.OriginalCenteredAdjacentResidual
