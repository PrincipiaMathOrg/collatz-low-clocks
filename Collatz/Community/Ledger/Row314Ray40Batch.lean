import Collatz.Community.Ledger.Row314BatchReplay
import Collatz.Community.Ledger.Row314Ray40Bridge

namespace CollatzConjecture.Row314Ray40Batch
open Row314CommonRank (parent Guard Below)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314CostedPointed (K)
open Row314Ray40Price
open Row314FootRank (idx)
open Row314OwnOneFullGradeTable (grade)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem prices : Row314BatchReplay.Prices fee := by
  refine ⟨tariff,positive,?_,?_⟩
  · intro c one
    by_cases held : Shield c
    · rw [shield_fee one held]; exact le_rfl
    by_cases bb : Buyer c
    · rw [at_buyer bb]; decide
    rw [outside_fee one held bb]
    exact (by decide : 2^30 ≤ 2^32*2^128).trans
      (Nat.mul_le_mul_left _ (Row314Ray40Bridge.factor_floor _))
  intro c five good donor
  rw [same (by omega) (by omega)]
  exact Row314StratifiedPrice.of_A grade five good donor

abbrev Residual := Row314BatchReplay.Residual Shield fee
noncomputable abbrev Discounted := Row314BatchReplay.Discounted Shield fee
abbrev Callback := Row314BatchReplay.Callback Shield fee
noncomputable abbrev weight := Row314BatchReplay.weight Shield fee

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  rintro ⟨_,h,_,_,_,term,_⟩
  exact Row314Ray40Requests.no_terminal h t term

theorem outside {h : ℕ} (cb : Callback h) : ¬Buyer (parent h) := by
  rintro ⟨t,eq⟩
  rcases cb with ⟨rem,own⟩ | disc
  · rcases rem.1 with ⟨_,on⟩|⟨five,_⟩
    · exact on.2 ⟨t,eq⟩
    have hv := own.1
    change (82+288*h)%576=82 at hv
    omega
  rw [eq] at disc
  exact unmarked t disc

theorem one {h : ℕ} (cb : Callback h) : Row314OwnTwoLift.OwnOne (parent h) :=
  Row314CostedPointed.only_height_one cb

theorem split_price {h : ℕ} (cb : Callback h) :
    (Discounted (parent h) ∧ weight (parent h) = parent h) ∨
    (¬Discounted (parent h) ∧ Shield (parent h) ∧ weight (parent h) = K*(2^30*parent h)) := by
  classical
  by_cases hit : Discounted (parent h)
  · exact Or.inl ⟨hit, Row314CostlyTerminalLift.at_discount hit⟩
  have own := (one cb).1
  have held : Shield (parent h) := by
    rcases (cb.resolve_right hit).1.1 with ⟨_,on⟩|⟨five,_⟩
    · exact on
    change (82+288*h)%576=82 at own
    omega
  have live : Live (parent h) := Row314OwnOneTwinVariableClock.own1_live
    (by unfold parent at own; omega)
  refine Or.inr ⟨hit,held,?_⟩
  have sameW : weight (parent h) = K*stock scale (parent h) :=
    Row314CostlyTerminalLift.at_retained hit
  rw [sameW,Row314Ray40Bridge.active live (by omega),shield_fee own held]
  rfl

theorem price_B (t : ℕ) : weight (buyer t) = K*(2^106*buyer t) := by
  classical
  have eq : weight (buyer t) = K*stock scale (buyer t) :=
    Row314CostlyTerminalLift.at_retained (unmarked t)
  have live : Live (buyer t) := ThreeRow224Price.live_of_cheap
    (ThreeHeightSixGateCertificates.safe_at (f:=⟨27023769890578,21134460321792⟩)
      (by decide +kernel) t).1 (Or.inr (by change (27023769890578+21134460321792*t)%288=82; omega))
  rw [eq,Row314Ray40Bridge.active live (by unfold buyer; omega),at_buyer ⟨t,rfl⟩]

theorem price_six {c : ℕ} (live : Live c) (six : c%4608=946) (r : R c) :
    weight c = K*(2^94*c) := by
  classical
  have fresh : ¬Discounted c := fun z => by have := z.1.1; omega
  have eq : weight c = K*stock scale c := Row314CostlyTerminalLift.at_retained fresh
  rw [eq,Row314Ray40Bridge.active live (by omega),low_six six r]

theorem price_left (t : ℕ) : weight (left t) = K*(2^94*left t) := by
  apply price_six _ (by unfold left; omega) (left_available t)
  exact ThreeRow224Price.live_of_cheap
    (ThreeHeightSixGateCertificates.safe_at (f:=⟨77740676369774002,60798594969501696⟩)
      (by decide +kernel) t).1 (Or.inr (by change (77740676369774002+60798594969501696*t)%288=82; omega))

theorem price_right (t : ℕ) : weight (right t) = K*(2^94*right t) := by
  apply price_six _ (by unfold right; omega) (right_available t)
  exact ThreeRow224Price.live_of_cheap
    (ThreeHeightSixGateCertificates.safe_at (f:=⟨27672340367951794,21641687369515008⟩)
      (by decide +kernel) t).1 (Or.inr (by change (27672340367951794+21641687369515008*t)%288=82; omega))

/-- A single absolute threshold handles both comparisons, strictly below
the repriced caller even after actual costly terminals are discounted. -/
theorem orders (t : ℕ) : weight (right t) < weight (left t) ∧ weight (left t) < weight (buyer t) := by
  rw [price_right,price_left,price_B]
  constructor <;> apply Nat.mul_lt_mul_of_pos_left _ (Nat.succ_pos _) <;> unfold left
  · unfold right; omega
  unfold buyer; omega

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Below weight P (buyer t)) : Q P (buyer t) := by
  obtain ⟨r,l⟩ := orders t
  exact bridge inv t (below _ (by unfold left; omega) (by unfold left; omega) l)
    (below _ (by unfold right; omega) (by unfold right; omega) (r.trans l))

def Source (h : ℕ) : Prop :=
  Guard h ∧ Callback h ∧ ¬Row314PaidCrossed.PaidCrossed weight h ∧
    ¬Row314BatchSeedCriterion.Covered h ∧ ¬Buyer (parent h)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → Below weight P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine (Row314BatchReplay.open_steps_iff prices (Row314Ray40Bridge.purchases invariant)).trans ⟨?_,?_⟩
  · rintro all h ⟨g,cb,miss,seed,_⟩
    exact all h g cb miss seed
  intro rest h g cb miss seed
  exact rest h ⟨g,cb,miss,seed,outside cb⟩

#print axioms prices
#print axioms outside
#print axioms one
#print axioms split_price
#print axioms orders
#print axioms pay
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray40Batch
