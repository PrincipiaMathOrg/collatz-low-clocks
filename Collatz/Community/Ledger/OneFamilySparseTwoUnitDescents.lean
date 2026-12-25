import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.OneFamilyRetainedSource

namespace CollatzConjecture.OneFamilySparseTwoUnitDescents
open Function TriplingOneFamilySparseRequests

set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem run (i a s b d k : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*k)=b+d*k := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*k=a+2^i*(u*k) by rw [hu];ring,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

private theorem label_of_meeting {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {x y i j : ℕ} (meet : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have left := OneFamilyChainEndToEnd.label_iterate inv i x
  have right := OneFamilyChainEndToEnd.label_iterate inv j y
  rw [meet] at left
  exact left.trans right.symm

private theorem lower6159 (j : ℕ) :
    shortcutStep^[38] (1014306361066+2473901162496*j)=4288773926+10460353203*j :=
  run 38 1014306361066 2473901162496 4288773926 10460353203 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper6159 (j : ℕ) :
    shortcutStep^[38] (9128757249593+22265110462464*j)=4288773926+10460353203*j :=
  run 38 9128757249593 22265110462464 4288773926 10460353203 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem source6159 (j : ℕ) :
    shortcutStep^[24] (1671525375+4076863488*j)=4288773926+10460353203*j :=
  run 24 1671525375 4076863488 4288773926 10460353203 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem unit6159 (j : ℕ) :
    shortcutStep^[21] (208940671+509607936*j)=4288773926+10460353203*j :=
  run 21 208940671 509607936 4288773926 10460353203 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The original parent comparison on the synchronized cofactor progression. -/
theorem pay6159 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Q P (526307050+301989888*(3357+8192*j)) := by
  change P (526307050+301989888*(3357+8192*j)) ↔ P (9*(526307050+301989888*(3357+8192*j))-1)
  rw [show 9*(526307050+301989888*(3357+8192*j))-1=9128757249593+22265110462464*j by omega]
  rw [show 526307050+301989888*(3357+8192*j)=1014306361066+2473901162496*j by ring]
  exact label_of_meeting inv ((lower6159 j).trans (upper6159 j).symm)

/-- The same certificate takes the original source to its earlier positive unit. -/
theorem descend6159 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (867327+497664*(3357+8192*j)) ↔ P (108415+62208*(3357+8192*j)) := by
  rw [show 867327+497664*(3357+8192*j)=1671525375+4076863488*j by ring,
      show 108415+62208*(3357+8192*j)=208940671+509607936*j by ring]
  exact label_of_meeting inv ((source6159 j).trans (unit6159 j).symm)

private theorem lower6160 (j : ℕ) :
    shortcutStep^[35] (22722563818+309237645312*j)=85402154+1162261467*j :=
  run 35 22722563818 309237645312 85402154 1162261467 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper6160 (j : ℕ) :
    shortcutStep^[35] (204503074361+2783138807808*j)=85402154+1162261467*j :=
  run 35 204503074361 2783138807808 85402154 1162261467 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem source6160 (j : ℕ) :
    shortcutStep^[21] (37445631+509607936*j)=85402154+1162261467*j :=
  run 21 37445631 509607936 85402154 1162261467 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem unit6160 (j : ℕ) :
    shortcutStep^[18] (4680703+63700992*j)=85402154+1162261467*j :=
  run 18 4680703 63700992 85402154 1162261467 j (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The original parent comparison on the synchronized cofactor progression. -/
theorem pay6160 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Q P (375312106+301989888*(74+1024*j)) := by
  change P (375312106+301989888*(74+1024*j)) ↔ P (9*(375312106+301989888*(74+1024*j))-1)
  rw [show 9*(375312106+301989888*(74+1024*j))-1=204503074361+2783138807808*j by omega]
  rw [show 375312106+301989888*(74+1024*j)=22722563818+309237645312*j by ring]
  exact label_of_meeting inv ((lower6160 j).trans (upper6160 j).symm)

/-- The same certificate takes the original source to its earlier positive unit. -/
theorem descend6160 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (618495+497664*(74+1024*j)) ↔ P (77311+62208*(74+1024*j)) := by
  rw [show 618495+497664*(74+1024*j)=37445631+509607936*j by ring,
      show 77311+62208*(74+1024*j)=4680703+63700992*j by ring]
  exact label_of_meeting inv ((source6160 j).trans (unit6160 j).symm)

end CollatzConjecture.OneFamilySparseTwoUnitDescents
