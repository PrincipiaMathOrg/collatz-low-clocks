import Collatz.Community.Ledger.OriginalRelativeMeetingWindow

/-! # Realizing any admissible live meeting word at the appropriate input size

Both estimates for exceptional upper arrivals are uniform in the
physical intercept at a fixed scale. Thus a separate bound for each
choice of binary seed or prescribed clock is unnecessary.
-/
namespace CollatzConjecture.OriginalExactClockRealization

open Finset Filter Function
open OriginalRelativeMeetingWindow (Prefix Exact Admitted)
open OriginalTwelveJointResidual (NoUpper)
open OriginalRowZeroTwelveShortPath (accepts)
open OriginalRowZeroLateCount (bad)
open WidePaidProgression (stride)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private transient free from Collatz.Community.Ledger.OriginalRepeatingMeetingResidual
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 10000

def GoodScale (m : ℕ) : Prop := ∀ A,2^(1000*m)≤A → A ≡ 10 [MOD 3^(10*m-1)] →
  ∃ t<count m,NoUpper (A+stride m*t) (2000*m)

theorem uniform (cz : CZRational23) : ∀ᶠ m in atTop, GoodScale m := by
  classical
  filter_upwards [eventually_ge_atTop (33:ℕ),OriginalTransientShortPath.scaled 10 89 3
    (by decide) (by decide) (by decide) transient free,OriginalRowZeroLateCount.scaled cz 3]
    with m large short long
  intro A high near
  have ap : 0<A := (by positivity : 0<(2:ℕ)^(1000*m)).trans_le high
  have first:=short A high near
  have second:=long A ap
  have nonempty : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega))
  let excluded:=accepts m A ∪ bad m A (count m)
  have small : excluded.card<count m := by
    have union:=card_union_le (accepts m A) (bad m A (count m))
    change excluded.card≤_ at union
    omega
  have existsGood : ∃ t ∈ range (count m), t∉excluded := by
    by_contra! miss
    have sub : range (count m)⊆excluded := fun _ h=>miss _ h
    exact small.not_ge (by simpa only [card_range] using card_le_card sub)
  obtain ⟨t,rng,good⟩:=existsGood
  have inside:=mem_range.mp rng
  refine ⟨t,inside,OriginalUpperWindowDensity.success_of_avoids (A:=fun _=>A) large inside
    (high.trans (Nat.le_add_right ..)) (fun h=>good (mem_union_left _ h)) (fun h=>good (mem_union_right _ h))⟩

def WordAt (r : ℕ) : Prop :=
  ∃ b>0,b<2^r ∧ b%16=10 ∧ ∀ B, B ≡ b [MOD 2^r] → Prefix r B

theorem clock_bound {m r : ℕ} (big : 2000 ≤ m) (low : 314*m≤r)
    (high : r<314*(m+1)) : 2*3^(2*r)<2^(1000*m) := by
  let j:=2*r/17+1
  have num : 27*j+2≤1000*m := by dsimp only [j];omega
  have a : 2*r≤17*j := by dsimp only [j];omega
  have rate : 3^(2*r) ≤ 2^(27*j) := calc
    _ ≤ 3^(17*j) := Nat.pow_le_pow_right (by decide) a
    _ = (3^17)^j := pow_mul ..
    _ ≤ (2^27)^j := Nat.pow_le_pow_left (by decide +kernel : 3^17≤2^27) j
    _ = _ := (pow_mul ..).symm
  calc
    _ ≤ 2*2^(27*j) := Nat.mul_le_mul_left 2 rate
    _ = 2^(27*j+1) := by rw [pow_succ];ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

/-- Uniformity in the binary word is essential when its length is itself prescribed. -/
theorem realized {m r : ℕ} (big : 2000 ≤ m) (scale : GoodScale m) (low : 314*m≤r)
    (high : r<314*(m+1)) (word : WordAt r) :
    ∃ B, S B ∧ Residual4 B ∧ Exact B r := by
  have wide:=clock_bound big low high
  obtain ⟨b,bp,bs,digits,head⟩:=word
  obtain ⟨A,floor,near,rows⟩:=OriginalRelativeMeetingWindow.word_block big (by omega : 4≤r)
    (by omega) (by omega) (by omega) wide bp bs digits head
  obtain ⟨t,inside,no⟩:=scale A floor near
  obtain ⟨cap,adm,clock⟩:=rows t inside
  exact ⟨_,membership adm.large adm.profile adm.live,
    OriginalJointReturnResidual.scaled adm.large le_rfl adm.profile adm.live cap (D:=0) (by omega) rfl no,clock⟩

/-- For every sufficiently large r with a live meeting word, some
actual fourth-residual input has unique optimal clock pair (r,r). -/
theorem eventually_realized (cz : CZRational23) :
    ∀ᶠ r in atTop, WordAt r → ∃ B,S B ∧ Residual4 B ∧ Exact B r := by
  obtain ⟨N,late⟩:=eventually_atTop.1 (uniform cz)
  filter_upwards [eventually_ge_atTop (314*(N+2000))] with r after
  intro word
  let m:=r/314
  have large : 2000 ≤ m := by dsimp only [m];omega
  have ready : N ≤ m := by dsimp only [m];omega
  exact realized large (late m ready) (Nat.mul_div_le r 314)
    (by dsimp only [m];omega) word

#print axioms uniform
#print axioms eventually_realized
end CollatzConjecture.OriginalExactClockRealization
