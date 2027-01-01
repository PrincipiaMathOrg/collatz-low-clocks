import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.OriginalRowZeroDistinctDefects
import Collatz.Community.Ledger.OriginalPrimitiveTwoContacts

/-! Composition of the seven translated row-zero charts requires equality of a
child label and a parent label. Eleven binary digits separate all seven fixed
charts. The primitive twelve-step word admits a different translation in
which two successive ordinary reductions share a middle label. -/
namespace CollatzConjecture.OriginalRowZeroChartComposition

open OriginalRowZeroTemplateRealization (Ray)
open OriginalRowZeroDistinctDefects (Branch chart primitiveB primitiveC)
open OriginalPrimitiveTwoContacts (B C D Edge)
open OriginalRowZeroPrimitiveChains (RowLive)

private theorem line (a q t : ℕ) : a+q*t ≡ a [MOD q] := by
  change (a+q*t)%q = a%q
  rw [Nat.add_mul_mod_self_left]

/-- Two positive-stride natural affine rays have arbitrarily large common values
exactly when their offsets agree modulo the gcd of the strides. -/
theorem affine_cofinal_iff {a b p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (∀ L : ℕ, ∃ v w : ℕ, L < a+p*v ∧ a+p*v = b+q*w) ↔ a ≡ b [MOD p.gcd q] := by
  constructor
  · intro all
    obtain ⟨v,w,_,eqn⟩ := all 0
    have left := (line a p v).of_dvd (Nat.gcd_dvd_left p q)
    have right := (line b q w).of_dvd (Nat.gcd_dvd_right p q)
    rw [eqn] at left
    exact left.symm.trans right
  · intro compatible L
    obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder' compatible
    let n := L+a+b+1
    let z := u+(p*q)*n
    have enough : n ≤ p*q*n := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hq)
    have cap : n ≤ z := by dsimp [z]; omega
    have lo : L < z ∧ a ≤ z ∧ b ≤ z := by dsimp [n] at cap; omega
    have shift : z ≡ u [MOD p*q] := line u (p*q) n
    have za := (shift.of_dvd (show p ∣ p*q from ⟨q,rfl⟩)).trans hu
    have zb := (shift.of_dvd (show q ∣ p*q from ⟨p,Nat.mul_comm ..⟩)).trans hv
    obtain ⟨v,vv⟩ := (Nat.modEq_iff_exists_eq_add lo.2.1).mp za.symm
    obtain ⟨w,ww⟩ := (Nat.modEq_iff_exists_eq_add lo.2.2).mp zb.symm
    exact ⟨v,w,vv ▸ lo.1,vv.symm.trans ww⟩

/-- Apply the compatibility test to the child side of one chart and the parent
side of the next. -/
theorem chart_cofinal_iff (f g : Ray) :
    (∀ L : ℕ, ∃ v w : ℕ, L < f.C v ∧ f.C v = g.B w) ↔
      f.c ≡ g.b [MOD f.cp.gcd g.bp] :=
  affine_cofinal_iff (by unfold Ray.cp; positivity) (by unfold Ray.bp; positivity)

private theorem residues (i : Branch) (v : ℕ) :
    (chart i).C v ≡ (chart i).c [MOD 2048] ∧
    (chart i).B v ≡ (chart i).b [MOD 2048] := by
  have widths : 2048 ∣ (chart i).cp ∧ 2048 ∣ (chart i).bp := by cases i <;> decide +kernel
  exact ⟨(line _ _ _).of_dvd widths.1,(line _ _ _).of_dvd widths.2⟩

/-- At ten bits the only compatible pair is the fifteen-B child and the
twelve-step parent. Their common residue is 282. -/
theorem collision_at_ten (i j : Branch) (v w : ℕ) :
    (chart i).C v ≡ (chart j).B w [MOD 1024] ↔ i = .fifteenB ∧ j = .twelve := by
  have left := (residues i v).1.of_dvd (by decide : 1024 ∣ 2048)
  have right := (residues j w).2.of_dvd (by decide : 1024 ∣ 2048)
  have base : (chart i).c ≡ (chart j).b [MOD 1024] ↔
      i = .fifteenB ∧ j = .twelve := by cases i <;> cases j <;> decide +kernel
  exact ⟨fun h => base.mp (left.symm.trans (h.trans right)),
    fun h => left.trans ((base.mpr h).trans right.symm)⟩

theorem separate (i j : Branch) (v w : ℕ) :
    ¬ (chart i).C v ≡ (chart j).B w [MOD 2048] := by
  have bases : ¬ (chart i).c ≡ (chart j).b [MOD 2048] := by
    cases i <;> cases j <;> decide +kernel
  exact fun h => bases ((residues i v).1.symm.trans (h.trans (residues j w).2))

/-- Eleven is the sharp common dyadic precision for detecting this obstruction. -/
theorem separation_iff (h : ℕ) :
    (∀ (i j : Branch) (v w : ℕ), ¬ (chart i).C v ≡ (chart j).B w [MOD 2^h]) ↔ 11 ≤ h := by
  constructor
  · intro all
    by_contra! small
    have ten := (collision_at_ten .fifteenB .twelve 0 0).mpr ⟨rfl,rfl⟩
    exact all .fifteenB .twelve 0 0 (ten.of_dvd (pow_dvd_pow 2 (by omega : h ≤ 10)))
  · intro wide i j v w hit
    exact separate i j v w (hit.of_dvd (pow_dvd_pow 2 wide))

/-- The seven fixed translated charts admit no literal child-to-parent concatenation. -/
theorem no_concatenation (i j : Branch) (v w : ℕ) : (chart i).C v ≠ (chart j).B w :=
  fun eqn => separate i j v w (congrArg (fun n : ℕ => n%2048) eqn)

/-- The primitive twelve-word strides have gcd 144, and their two offsets differ
by 473 times 144. Their arithmetic intersection is cofinal. -/
theorem twelve_primitive_cofinal (L : ℕ) :
    ∃ v w, L < primitiveC .twelve v ∧ primitiveC .twelve v = primitiveB .twelve w := by
  have phase : 1003546 ≡ 1071658 [MOD Nat.gcd (2^15*9) (2^4*3^9)] := by decide +kernel
  obtain ⟨v,w,high,eqn⟩ := (affine_cofinal_iff (by positivity) (by positivity)).mpr phase L
  refine ⟨v,w,?_,?_⟩
  · change L < 1003546+2^15*(9*v)
    simpa only [Nat.mul_assoc] using high
  · change 1003546+2^15*(9*v) = 1071658+2^4*(3^9*w)
    simpa only [Nat.mul_assoc] using eqn

def firstIndex (v : ℕ) : ℕ := 2009944 + 2^41*3^7*v
def secondIndex (v : ℕ) : ℕ := 1882197 + 2^52*v

/-- Within the common primitive parametrization, the original chart and the two
successive retranslated edges occupy three distinct binary residue classes. -/
theorem twelve_addresses (v w : ℕ) :
    OriginalRowZeroDistinctDefects.location .twelve w % 8192 = 5 ∧
    firstIndex v % 8192 = 2904 ∧ secondIndex v % 8192 = 6229 := by
  change (5+8192*w)%8192 = 5 ∧ (2009944+4809263859892224*v)%8192 = 2904 ∧
    (1882197+4503599627370496*v)%8192 = 6229
  omega

/-- Both edges of the separately constructed two-contact chart lie on the original
primitive twelve-step word, at these explicit parameters. -/
theorem retranslated_labels (v : ℕ) :
    primitiveB .twelve (firstIndex v) = B v ∧ primitiveC .twelve (firstIndex v) = C v ∧
    primitiveB .twelve (secondIndex v) = C v ∧ primitiveC .twelve (secondIndex v) = D v := by
  change 1071658+2^4*(3^9*(firstIndex v)) = 632988715690+(2^45*3^16)*v ∧
    1003546+2^15*(9*(firstIndex v)) = 592757608474+(2^56*3^9)*v ∧
    1071658+2^4*(3^9*(secondIndex v)) = 592757608474+(2^56*3^9)*v ∧
    1003546+2^15*(9*(secondIndex v)) = 555083485210+(2^67*9)*v
  unfold firstIndex secondIndex
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- The new middle label is separated from every old starting chart at the same
eleven-bit precision. -/
theorem retranslated_middle_separate (v : ℕ) (j : Branch) (w : ℕ) :
    ¬ C v ≡ (chart j).B w [MOD 2048] := by
  have same : C v ≡ (chart .twelve).C 0 [MOD 2048] := by
    change (592757608474+(2^56*3^9)*v)%2048 = 26
    norm_num
    omega
  exact fun con => separate .twelve j 0 w (same.symm.trans con)

/-- For a live outer source, the retranslation gives two genuine funded
ordinary comparisons with the identical physical middle label. -/
theorem retranslated_edges (v : ℕ) (live : RowLive (B v)) :
    primitiveC .twelve (firstIndex v) = primitiveB .twelve (secondIndex v) ∧
    Edge (primitiveB .twelve (firstIndex v)) (primitiveC .twelve (firstIndex v)) 45 ∧
    Edge (primitiveB .twelve (secondIndex v)) (primitiveC .twelve (secondIndex v)) 56 := by
  obtain ⟨p,q,r,s⟩ := retranslated_labels v
  rw [p,q,r,s]
  exact ⟨rfl,OriginalPrimitiveTwoContacts.edges v live⟩

#print axioms affine_cofinal_iff
#print axioms separation_iff
#print axioms retranslated_edges
end CollatzConjecture.OriginalRowZeroChartComposition
