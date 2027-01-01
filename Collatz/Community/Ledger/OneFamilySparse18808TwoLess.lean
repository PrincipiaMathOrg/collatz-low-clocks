import Collatz.Community.Ledger.OneFamilySparseMaximumSmallerSender

namespace CollatzConjecture.OneFamilySparse18808TwoLess
open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

/-- The positive smaller sender supplies the centre at every original cofactor. -/
theorem original_of_meeting (t h k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*t))
    (hit : shortcutStep^[h] (9*(13476627791+10460353203*t)-1)=shortcutStep^[k] (13476627791+10460353203*t) ∨
           shortcutStep^[h] (3*(13476627791+10460353203*t)-7)=shortcutStep^[k] (13476627791+10460353203*t)) :
    Q P (326743752981898+253613523861504*t) := by
  have send := row 1661904665 1289945088 16 13476627791 10460353203 t (by decide) (by decide +kernel)
  rcases hit with src | upper
  · apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller t (1661904665+1289945088*t) (h+16) (k+16) inv below (by omega) (by omega)
    left
    have start := row 1661904667 1289945088 16 121289650118 94143178827 t (by decide) (by decide +kernel)
    rw [show 9*(13476627791+10460353203*t)-1=121289650118+94143178827*t by omega] at src
    simp only [Function.iterate_add_apply,start,send]
    exact (show shortcutStep^[h] (121289650118+94143178827*t)=shortcutStep^[k] (13476627791+10460353203*t) from src)
  · apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller t (1661904665+1289945088*t) (h+6) (k+16) inv below (by omega) (by omega)
    right
    have start := row 31944599201 24794911296 6 40429883366 31381059609 t (by decide) (by decide +kernel)
    rw [show 3*(13476627791+10460353203*t)-7=40429883366+31381059609*t by omega] at upper
    simp only [Function.iterate_add_apply,start,send]
    exact (show shortcutStep^[h] (40429883366+31381059609*t)=shortcutStep^[k] (13476627791+10460353203*t) from upper)

theorem source510 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(510+4194304*j))) :
    Q P (326743752981898+253613523861504*(510+4194304*j)) := by
  apply original_of_meeting (510+4194304*j) 22 22 inv below
  left
  rw [show 9*(13476627791+10460353203*(510+4194304*j))-1=48134310851888+394865111526801408*j by omega,
      show 13476627791+10460353203*(510+4194304*j)=5348256761321+43873901280755712*j by omega]
  exact (row 48134310851888 394865111526801408 22 2032959166643 16677181699666569 j (by decide) (by decide +kernel)).trans
    (row 5348256761321 43873901280755712 22 2032959166643 16677181699666569 j (by decide) (by decide +kernel)).symm

theorem upper1200 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(1200+4194304*j))) :
    Q P (326743752981898+253613523861504*(1200+4194304*j)) := by
  apply original_of_meeting (1200+4194304*j) 22 22 inv below
  right
  rw [show 3*(13476627791+10460353203*(1200+4194304*j))-7=37697701414166+131621703842267136*j by omega,
      show 13476627791+10460353203*(1200+4194304*j)=12565900471391+43873901280755712*j by omega]
  exact (row 37697701414166 131621703842267136 22 4776502641977 16677181699666569 j (by decide) (by decide +kernel)).trans
    (row 12565900471391 43873901280755712 22 4776502641977 16677181699666569 j (by decide) (by decide +kernel)).symm

theorem whole784 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(784+16384*j))) :
    Q P (326743752981898+253613523861504*(784+16384*j)) := by
  apply original_of_meeting (784+16384*j) 14 14 inv below
  right
  rw [show 3*(13476627791+10460353203*(784+16384*j))-7=24643180616822+514147280633856*j by omega,
      show 13476627791+10460353203*(784+16384*j)=8214393538943+171382426877952*j by omega]
  exact (row 24643180616822 514147280633856 14 3289467529847 68630377364883 j (by decide) (by decide +kernel)).trans
    (row 8214393538943 171382426877952 14 3289467529847 68630377364883 j (by decide) (by decide +kernel)).symm

#print axioms original_of_meeting
#print axioms source510
#print axioms upper1200
#print axioms whole784
end CollatzConjecture.OneFamilySparse18808TwoLess
