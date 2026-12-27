import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314BatchShieldCrossed

namespace CollatzConjecture.Row314AngularOriginalTranslation

open Function
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314CriticalOriginal (old L)
open Row314BatchPointed (weight Discounted)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock marked_price ordinary_price from Collatz.Community.Ledger.Row314BatchCrossedShield

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The physical index is 33738909447763085 + (2^88 · 3^9)v. -/
abbrev buyer (v : ℕ) := 19433611841911537042 + 3508757826228596152920882542542848*v
abbrev donor (v : ℕ) := 19433611841841085906 + 3508757826228596152920882542542848*v

private abbrev index29 (v : ℕ) := 6538825 + 1180591620717411303424*v
private abbrev index11 (v : ℕ) := 125687231 + 22692953975176569028608*v

private theorem on29 (v : ℕ) : buyer v = Row314Ray29Transfer.B (index29 v) := by
  change _ = 5004055690642+2972033482752*(6538825+1180591620717411303424*v)
  unfold buyer
  omega

private theorem on11 (v : ℕ) :
    donor v = 161728380370+154618822656*(index11 v) := by
  unfold donor index11
  omega

private theorem shared {a b k : ℕ} (h : shortcutStep^[k] a = shortcutStep^[k] b)
    (rate : shortcutSlope k a = shortcutSlope k b) (z : ℕ) :
    shortcutStep^[k] (a + 2^k*z) = shortcutStep^[k] (b + 2^k*z) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, h, rate]

/-- These two same-clock contacts are between corresponding arms on distinct rays. -/
theorem contacts (v : ℕ) :
    shortcutStep^[92] (buyer v) = shortcutStep^[92] (donor v) ∧
    shortcutStep^[94] (9*buyer v-1) = shortcutStep^[94] (9*donor v-1) := by
  constructor
  · have h := shared (k:=92) (a:=19433611841911537042) (b:=19433611841841085906)
        (by decide +kernel) (by decide +kernel) (708588*v)
    have a : buyer v = 19433611841911537042+2^92*(708588*v) := by unfold buyer; omega
    have b : donor v = 19433611841841085906+2^92*(708588*v) := by unfold donor; omega
    rw [a,b]
    exact h
  · have h := shared (k:=94) (a:=174902506577203833377) (b:=174902506576569773153)
        (by decide +kernel) (by decide +kernel) (1594323*v)
    have a : 9*buyer v-1 = 174902506577203833377+2^94*(1594323*v) := by
      unfold buyer
      omega
    have b : 9*donor v-1 = 174902506576569773153+2^94*(1594323*v) := by
      unfold donor
      omega
    rw [a,b]
    exact h

private theorem along {P : ℕ → Prop} (inv : Inv P) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- An arbitrary rank can spend exactly this one comparison if it is earlier. -/
theorem payAt {W : ℕ → ℕ} {P : ℕ → Prop} (inv : Inv P) (v : ℕ)
    (earlier : W (donor v) < W (buyer v)) (low : Below W P (buyer v)) : Q P (buyer v) := by
  obtain ⟨lo, hi⟩ := contacts v
  have left := along inv 92 (buyer v)
  have right := along inv 94 (9*buyer v-1)
  rw [lo] at left
  rw [hi] at right
  exact (left.trans (along inv 92 (donor v)).symm).trans
    ((low (donor v) (by unfold donor; omega) (by unfold donor; omega) earlier).trans
      ((along inv 94 (9*donor v-1)).trans right.symm))

private abbrev chartParameter (j : ℕ) :=
  198436489698494411973433343087371+1362610813831469602160960170745857*j+
  2339171884152397435280588361695232*j*j

/-- In compressed coordinates these are exactly z and z+576u. The integer expressions
    are twice their energies. Adding the lower residual 576 gives the corresponding buyer. -/
theorem charge_line (j : ℕ) :
    let p : ℤ := ↑(1774232830509726044480416888992 + 6091593448313534987709865525248*j)
    ∃ v : ℕ,
      2*((buyer v : ℤ)-576) = 3*(192*p)^2 + 3*(-31097)^2 + (-1-576*p)^2 + (-30172)^2 ∧
      2*((donor v : ℤ)-576) = 3*(192*p)^2 + 3*(-31097+576)^2 + (-1-576*p)^2 + (-30172+576)^2 := by
  dsimp only
  refine ⟨chartParameter j, ?_, ?_⟩ <;>
    simp only [buyer, donor, chartParameter, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] <;> ring

private theorem donor_shield (v : ℕ) : Shield (donor v) := by
  rw [on11]
  exact Row314CarrySixShield.direct (.ray11 _)

private theorem buyer_shield (v : ℕ) : Shield (buyer v) := by
  rw [on29]
  exact Row314CarrySixShield.direct (.ray29 _)

private theorem batch_cap {c : ℕ} (one : c % 576 = 82) (held : Shield c) : weight c ≤ L*c := by
  classical
  by_cases mark : Discounted c
  · rw [marked_price mark]
    exact Nat.le_mul_of_pos_left _ Row314CriticalOriginal.lp
  · rw [ordinary_price mark, shield_stock one held]
    change Row314CostedPointed.K*(2^30*c) ≤ (Row314CostedPointed.K*2^30)*c
    rw [Nat.mul_assoc]

/-- The price margin is at least L times 70,451,136 in each of the original currencies. -/
theorem margins (v : ℕ) :
    old (donor v)+L*70451136 ≤ old (buyer v) ∧
    weight (donor v)+L*70451136 ≤ weight (buyer v) := by
  have shift : donor v+70451136 = buyer v := by unfold donor buyer; omega
  have donorOne : donor v%576=82 := by unfold donor; omega
  have buyerOne : buyer v%576=82 := by unfold buyer; omega
  have safe : ¬Discounted (buyer v) := by
    rw [on29]
    exact Row314BatchShieldCrossed.ray29 (index29 v)
  have bw : weight (buyer v)=L*buyer v := by
    rw [ordinary_price safe, shield_stock buyerOne (buyer_shield v)]
    exact (Nat.mul_assoc _ _ _).symm
  have ow : old (buyer v)=L*buyer v := by
    rw [on29, Row314UnitContacts.price29]
  have add (w : ℕ) (cap : w ≤ L*donor v) : w+L*70451136 ≤ L*buyer v := by
    calc
      _ ≤ L*donor v + L*70451136 := Nat.add_le_add_right cap _
      _ = _ := by rw [← Nat.mul_add, shift]
  rw [ow, bw]
  exact ⟨add _ (Row314CriticalOriginal.cap_shield donorOne (donor_shield v)),
    add _ (batch_cap donorOne (donor_shield v))⟩

/-- Each original Below premise separately pays the buyer for any invariant predicate. -/
theorem pay {P : ℕ → Prop} (inv : Inv P) (v : ℕ) :
    (Below old P (buyer v) → Q P (buyer v)) ∧
    (Below weight P (buyer v) → Q P (buyer v)) := by
  obtain ⟨first,second⟩ := margins v
  have positive : 0<L*70451136 := Nat.mul_pos Row314CriticalOriginal.lp (by decide)
  exact ⟨payAt inv v (by omega), payAt inv v (by omega)⟩

end CollatzConjecture.Row314AngularOriginalTranslation
