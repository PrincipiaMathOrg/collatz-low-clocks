import Mathlib
import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314FootData

/-!
# r=12 upper H16 buyer: three receipted bridge helpers are `Ready`

Part lean-c338f2119336. Buyer `B(z) = 61761185959157074 + 77998046721343488 z`
(the r=12 class of n-344b078a7f). An exhaustive receipt-blind search over every
`a ≡ 2098 [MOD 2304]` with `|a/s - B0/B1| ≤ 1e-16` and every slope `s = 2^i 3^j`,
`9437184 ∣ s ≤ 2^30 B1` (414,724,255 helpers) found 401,781 helpers whose two arms join the lower and
upper root components at the depth-64 prefixes p1/p2/p3. Exactly three of them carry an
exact receipt, all at p3. They are listed here and proved `Ready` at the actual buyer:

* `H`  (i,j)=(54,20): Called via `Paired.of729_220` gate 0 and Foot `b729_257[17]`
  (the bridge of n-78112c595c, rediscovered by the search);
* `F1` (i,j)=(59,17): `from127` with Foot `b243_102[3]` (new);
* `F2` (i,j)=(38,30): `from127` with Foot `b81_68[20]` (new).

Adding all three to the n-344b078a7f pool gives 85,001 leaves (86,965 before),
and without the 10 DirectSupport (tag R) helpers 86,041 leaves, missing 0 in both cases.
-/

namespace CollatzConjecture.R12BridgeHelpers
open NativeProfileFlow (Ready ordinary)
set_option maxRecDepth 200000

abbrev NF := NativeUpperPathAPI.Form

structure PRow where
  i : ℕ
  j : ℕ
  u : ℕ
  p : ℕ
  f : NF
structure FRow where
  i : ℕ
  u : ℕ
  p : ℕ
  f : NF
def okP (A S : ℕ) (f0 : ThreeHeightSixGateCertificates.Form)
    (gs ts : List ThreeHeightSixGateCertificates.Gate) (x : PRow) : Bool :=
  if hi : x.i < gs.length then
    if hj : x.j < ts.length then
      decide (ordinary A S x.f.a x.f.s ∧
        (x.f.a = gs[x.i].form.constant + gs[x.i].form.slope * x.u ∧
          x.f.s = gs[x.i].form.slope * x.p ∧
          (f0.constant + f0.slope * x.u) % ts[x.j].form.slope = ts[x.j].form.constant % ts[x.j].form.slope ∧
          (f0.slope * x.p) % ts[x.j].form.slope = 0))
    else false
  else false

theorem readyP {A S : ℕ} {f0 : ThreeHeightSixGateCertificates.Form}
    {gs ts : List ThreeHeightSixGateCertificates.Gate}
    (pair : Row314FootCallerCheap.Paired f0 gs) (book : Row314FootRank.CompanionBook ts)
    (L : List PRow) (ok : L.all (okP A S f0 gs ts) = true) : ∀ x ∈ L, Ready A S x.f.a x.f.s := by
  intro x hx
  have h := List.all_eq_true.mp ok x hx
  unfold okP at h
  by_cases hi : x.i < gs.length
  · rw [dif_pos hi] at h
    by_cases hj : x.j < ts.length
    · rw [dif_pos hj] at h
      have h' := of_decide_eq_true h
      exact NativeProfileFlow.called pair book x.i x.j hi hj x.u x.p x.f.a x.f.s h'.1 h'.2
    · rw [dif_neg hj] at h
      exact absurd h (by simp)
  · rw [dif_neg hi] at h
    exact absurd h (by simp)

def okF (A S : ℕ) (ts : List ThreeHeightSixGateCertificates.Gate) (x : FRow) : Bool :=
  if hi : x.i < ts.length then
    decide (ordinary A S x.f.a x.f.s ∧
      (x.f.a = 36658 + 82944 * x.u ∧ x.f.s = 82944 * x.p ∧
        (65170 + 147456 * x.u) % ts[x.i].form.slope = ts[x.i].form.constant % ts[x.i].form.slope ∧
        (147456 * x.p) % ts[x.i].form.slope = 0))
  else false

theorem readyF {A S : ℕ} {ts : List ThreeHeightSixGateCertificates.Gate}
    (book : Row314FootRank.CompanionBook ts)
    (L : List FRow) (ok : L.all (okF A S ts) = true) : ∀ x ∈ L, Ready A S x.f.a x.f.s := by
  intro x hx
  have h := List.all_eq_true.mp ok x hx
  unfold okF at h
  by_cases hi : x.i < ts.length
  · rw [dif_pos hi] at h
    have h' := of_decide_eq_true h
    exact NativeProfileFlow.from127 book x.i hi x.u x.p x.f.a x.f.s h'.1 h'.2
  · rw [dif_neg hi] at h
    exact absurd h (by simp)


/-- The r=12 buyer form. -/
def b : NF := ⟨61761185959157074,77998046721343488,26⟩

/-- Helper `H`: `49736676348141379868392498 + 2^54*3^20 z`. -/
def H : PRow := ⟨0,17,5270287868514737008,6655833320221310976,⟨49736676348141379868392498,62812323716259432401731584,54⟩⟩
theorem H_ready : Ready b.a b.s H.f.a H.f.s :=
  readyP (A := b.a) (S := b.s) Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of729_257 [H] (by decide +kernel) H (List.mem_singleton_self _)
theorem H_slope : H.f.s = 2 ^ 54 * 3 ^ 20 := by
  first | rfl | decide | norm_num [H]

/-- Helper `F1`: `58947171968167561379883826 + 2^59*3^17 z`. -/
def F1 : FRow := ⟨3,710686390434118940247,897524058588526411776,⟨58947171968167561379883826,74444235515566734698348544,59⟩⟩
theorem F1_ready : Ready b.a b.s F1.f.a F1.f.s :=
  readyF (A := b.a) (S := b.s) Row314FootRank.CompanionBook.of243_102 [F1] (by decide +kernel) F1 (List.mem_singleton_self _)
theorem F1_slope : F1.f.s = 2 ^ 59 * 3 ^ 17 := by
  first | rfl | decide | norm_num [F1]

/-- Helper `F2`: `44813552882101445622767410 + 2^38*3^30 z`. -/
def F2 : FRow := ⟨20,540286854770706086308,682326912718312833024,⟨44813552882101445622767410,56594923448507739622342656,38⟩⟩
theorem F2_ready : Ready b.a b.s F2.f.a F2.f.s :=
  readyF (A := b.a) (S := b.s) Row314FootRank.CompanionBook.of81_68 [F2] (by decide +kernel) F2 (List.mem_singleton_self _)
theorem F2_slope : F2.f.s = 2 ^ 38 * 3 ^ 30 := by
  first | rfl | decide | norm_num [F2]

end CollatzConjecture.R12BridgeHelpers

#print axioms CollatzConjecture.R12BridgeHelpers.H_ready
#print axioms CollatzConjecture.R12BridgeHelpers.F1_ready
#print axioms CollatzConjecture.R12BridgeHelpers.F2_ready
