import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08PositiveFeeOnePaths

open Axis36OddGate (B N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (buyer_price live35)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314BatchRetainedShield (stock)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private theorem room (v : ℕ) :
    91204141618 + 7100*2^30*N v < 2^30*buyer v := by
  unfold N buyer B
  omega

private theorem exact_fee {c : ℕ} (outside : c % 576 ≠ 82) (wallet : stock c = c) :
    old c = K*c := by
  classical
  have retained : ¬ Discounted c := fun hit => outside hit.1.1
  have rate : old c = K*stock c := Row314CostlyTerminalLift.at_retained retained
  exact rate.trans (congrArg (fun x => K*x) wallet)

private theorem follow {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem upper_form {a : ℕ} (ha : 0 < a) (m R : ℕ) :
    9*(a+m*R)-1 = 9*a-1+(9*m)*R := by
  rw [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem paid_edge (v R h a m l ls u us : ℕ)
    (low : replay h a m = some (l,ls)) (high : replay h (9*a-1) (9*m) = some (u,us))
    (ha : 0 < a) (first : a ≤ 91204141618) (phase : (a+m*R)%9 = 1)
    (outside : (a+m*R)%576 ≠ 82) (wallet : stock (a+m*R) = a+m*R)
    (budget : m*R ≤ 7100*2^30*N v)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v)) :
    P (l+ls*R) ↔ P (u+us*R) := by
  have raw := (Nat.add_le_add first budget).trans_lt (room v)
  have price : old (a+m*R) < old (buyer v) := calc
    old (a+m*R) = K*(a+m*R) := exact_fee outside wallet
    _ < K*(2^30*buyer v) := Nat.mul_lt_mul_of_pos_left raw (Nat.succ_pos _)
    _ = L*buyer v := (Nat.mul_assoc K (2^30) (buyer v)).symm
    _ = old (buyer v) := (buyer_price _ (live35 v) (Row314B08GateFourGraph.unmarked _)).symm
  have positive : 0 < a+m*R := ha.trans_le (Nat.le_add_right a (m*R))
  have link := below (a+m*R) positive phase price
  have high_run : shortcutStep^[h] (9*(a+m*R)-1) = u+us*R := by
    rw [upper_form ha m R]
    exact replay_sound _ _ _ _ _ high R
  rw [← replay_sound _ _ _ _ _ low R, ← high_run]
  exact (follow inv h _).symm.trans (link.trans (follow inv h _))

private theorem edge1_72to1_61 (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 36750495627461354054044457602630966837248*R ≤ 7100*2^30*N v) :
    P (1+3^72*R) ↔ P (1+3^61*R) := by
  have wallet := Row314Shared54Coupons.wallet5 (0+60847228810955011271841753858048*R)
  rw [show 1460530 + 603979776*(0+60847228810955011271841753858048*R) =
      1460530+36750495627461354054044457602630966837248*R by omega] at wallet
  have physical := paid_edge v R 130 1460530 36750495627461354054044457602630966837248
    1 (3^61) 1 (3^72)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by omega) (by omega) wallet budget inv below
  exact physical.symm

private theorem edge1_61to1_60 (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 1722679482537250971283333950123326570496*R ≤ 7100*2^30*N v) :
    P (1+3^61*R) ↔ P (1+3^60*R) := by
  have wallet := Row314Shared54Coupons.wallet2 (0+89131682828547379792736944128*R)
  rw [show 11485200178 + 19327352832*(0+89131682828547379792736944128*R) =
      11485200178+1722679482537250971283333950123326570496*R by omega] at wallet
  have physical := paid_edge v R 124 11485200178 1722679482537250971283333950123326570496
    1 (3^61) 1 (3^60)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by omega) (by omega) wallet budget inv below
  exact physical

private theorem edge1_60to1_71 (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 12250165209153784684681485867543655612416*R ≤ 7100*2^30*N v) :
    P (1+3^60*R) ↔ P (1+3^71*R) := by
  have wallet := Row314Shared54Coupons.wallet5 (0+20282409603651670423947251286016*R)
  rw [show 1460530 + 603979776*(0+20282409603651670423947251286016*R) =
      1460530+12250165209153784684681485867543655612416*R by omega] at wallet
  have physical := paid_edge v R 130 1460530 12250165209153784684681485867543655612416
    1 (3^60) 1 (3^71)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by omega) (by omega) wallet budget inv below
  exact physical

private theorem edge2_71to2_60 (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 6125082604576892342340742933771827806208*R ≤ 7100*2^30*N v) :
    P (2+3^71*R) ↔ P (2+3^60*R) := by
  have wallet := Row314Shared54Coupons.wallet5 (0+10141204801825835211973625643008*R)
  rw [show 1460530 + 603979776*(0+10141204801825835211973625643008*R) =
      1460530+6125082604576892342340742933771827806208*R by omega] at wallet
  have physical := paid_edge v R 129 1460530 6125082604576892342340742933771827806208
    2 (3^60) 2 (3^71)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by omega) (by omega) wallet budget inv below
  exact physical.symm

private theorem edge2_60to1_55 (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 1938014417854407342693750693888742391808*R ≤ 7100*2^30*N v) :
    P (2+3^60*R) ↔ P (1+3^55*R) := by
  have wallet := Row314Shared54Coupons.wallet40 (2+50136571591057901133414531072*R)
  rw [show 13894730290 + 38654705664*(2+50136571591057901133414531072*R) =
      91204141618+1938014417854407342693750693888742391808*R by omega] at wallet
  have physical := paid_edge v R 121 91204141618 1938014417854407342693750693888742391808
    1 (3^55) 2 (3^60)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by omega) (by omega) wallet budget inv below
  exact physical.symm

private theorem edge1_55to1_60 (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 191408831393027885698148216680369618944*R ≤ 7100*2^30*N v) :
    P (1+3^55*R) ↔ P (1+3^60*R) := by
  have wallet := Row314Shared54Coupons.wallet44 (3+158456325028528675187087900672*R)
  rw [show 578518066 + 1207959552*(3+158456325028528675187087900672*R) =
      4202396722+191408831393027885698148216680369618944*R by omega] at wallet
  have physical := paid_edge v R 124 4202396722 191408831393027885698148216680369618944
    1 (3^55) 1 (3^60)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by omega) (by omega) wallet budget inv below
  exact physical

theorem decrement (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 36750495627461354054044457602630966837248*R ≤ 7100*2^30*N v) :
    P (1+3^72*R) ↔ P (1+3^71*R) := by
  have h0 := edge1_72to1_61 v R inv below budget
  have h1 := edge1_61to1_60 v R inv below
    ((Nat.mul_le_mul_right R (by decide : 1722679482537250971283333950123326570496 ≤ 36750495627461354054044457602630966837248)).trans budget)
  have h2 := edge1_60to1_71 v R inv below
    ((Nat.mul_le_mul_right R (by decide : 12250165209153784684681485867543655612416 ≤ 36750495627461354054044457602630966837248)).trans budget)
  exact h0.trans (h1.trans h2)

theorem «convert» (v R : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Below old P (buyer v))
    (budget : 12250165209153784684681485867543655612416*R ≤ 7100*2^30*N v) :
    P (2+3^71*R) ↔ P (1+3^71*R) := by
  have h0 := edge2_71to2_60 v R inv below
    ((Nat.mul_le_mul_right R (by decide : 6125082604576892342340742933771827806208 ≤ 12250165209153784684681485867543655612416)).trans budget)
  have h1 := edge2_60to1_55 v R inv below
    ((Nat.mul_le_mul_right R (by decide : 1938014417854407342693750693888742391808 ≤ 12250165209153784684681485867543655612416)).trans budget)
  have h2 := edge1_55to1_60 v R inv below
    ((Nat.mul_le_mul_right R (by decide : 191408831393027885698148216680369618944 ≤ 12250165209153784684681485867543655612416)).trans budget)
  have h3 := edge1_60to1_71 v R inv below budget
  exact h0.trans (h1.trans (h2.trans h3))

#print axioms decrement
#print axioms «convert»
end CollatzConjecture.Row314B08PositiveFeeOnePaths
