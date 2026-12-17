import Collatz.Community.Ledger.Row314OriginalPriceWindow
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314SharedTritIntervals
open Row314CriticalOriginal (old)
open Row314AffineWordReplay (run sound)
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow
open private guard_one from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

private theorem unit_label {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {x : ℕ}
    (p : 0<x) : ∃ z, 0<z ∧ z%3≠0 ∧ 2*z≤3*x+1 ∧ (P x ↔ P z) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases unit : x%3≠0
    · exact ⟨x,p,unit,by omega,Iff.rfl⟩
    by_cases ev : x%2=0
    · obtain ⟨z,zp,u,l,h⟩ := ih (x/2) (by omega) (by omega)
      have a := inv x
      rw [shortcutStep,if_pos (Nat.even_iff.mpr ev)] at a
      exact ⟨z,zp,u,by omega,a.trans h⟩
    have a := inv x
    rw [shortcutStep,if_neg (fun e => ev (Nat.even_iff.mp e))] at a
    exact ⟨(3*x+1)/2,by omega,by omega,by omega,a⟩

private theorem labels {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem odd_prefix (h : ℕ) : ∀ u, 0<u →
    shortcutStep^[h] (2^h*u-1)=3^h*u-1 := by
  induction h with
  | zero => intro u _; simp
  | succ h ih =>
    intro u pos
    rw [Function.iterate_succ_apply]
    have a : 0<2^h*u := Nat.mul_pos (by positivity) pos
    have step : shortcutStep (2^(h+1)*u-1)=2^h*(3*u)-1 := by
      rw [show 2^(h+1)*u=2*(2^h*u) by ring,show 2^h*(3*u)=3*(2^h*u) by ring]
      generalize 2^h*u=X at a ⊢
      rw [shortcutStep,if_neg (by rw [Nat.even_iff]; omega)]
      omega
    rw [step,ih (3*u) (by omega)]
    rw [show 3^h*(3*u)=3^(h+1)*u by ring]

structure Anchor where
  odds : ℕ
  first : ℕ
  stride : ℕ
  suffix : ℕ

structure Chart where
  residue : ℕ
  depth : ℕ
  lower : Anchor
  upper : Anchor

def buyer (c : Chart) (j : ℕ) := 82+576*(c.residue+3^c.depth*j)
private abbrev base (c : Chart) := 82+576*c.residue
private abbrev stride (c : Chart) := 576*3^c.depth

private def Port (c : Chart) (a : Anchor) (start step y s : ℕ) : Prop :=
  0 < a.first ∧ 1 < 2^a.odds*a.first ∧
  3*(Row314SignBudget.fee*(3*(2^a.odds*a.first-1)+1)) ≤ 7*base c ∧
  9*(Row314SignBudget.fee*(2^a.odds*a.stride)) ≤ 7*stride c ∧
  run 3 start step = some (y,s) ∧
  run a.suffix (3^a.odds*a.first-1) (3^a.odds*a.stride) = some (y,s)
private instance (c a b d y s) : Decidable (Port c a b d y s) := by
  unfold Port; infer_instance

def valid (c : Chart) : Bool := decide (
  Port c c.lower (base c) (stride c) (31+216*c.residue) (216*3^c.depth) ∧
  Port c c.upper (9*base c-1) (9*stride c) (830+5832*c.residue) (5832*3^c.depth))

private theorem pay {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    {c : Chart} {a : Anchor} {start step y s : ℕ} (h : Port c a start step y s) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer c j)) : P (start+step*j) ↔ P 1 := by
  obtain ⟨ha,positive,first_cash,next_cash,head,suffix⟩ := h
  let u := a.first+a.stride*j
  have hu : 0<u := Nat.add_pos_left ha _
  have A0 : 0<2^a.odds*a.first := Nat.mul_pos (by positivity) ha
  have A : 0<2^a.odds*u-1 := by
    have le : 2^a.odds*a.first ≤ 2^a.odds*u :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  have origin : buyer c j = base c + stride c*j := by simp only [buyer,base,stride]; ring
  have L : 2^a.odds*u-1=(2^a.odds*a.first-1)+(2^a.odds*a.stride)*j := by
    dsimp [u]; rw [Nat.mul_add,←Nat.mul_assoc]; omega
  have cash : 3*(Row314SignBudget.fee*(3*(2^a.odds*u-1)+1))≤7*old (buyer c j) := by
    calc
      _ = 3*(Row314SignBudget.fee*(3*(2^a.odds*a.first-1)+1)) +
          (9*(Row314SignBudget.fee*(2^a.odds*a.stride)))*j := by rw [L]; ring
      _ ≤ 7*base c + (7*stride c)*j := Nat.add_le_add first_cash (Nat.mul_le_mul_right j next_cash)
      _ = 7*buyer c j := by rw [origin]; ring
      _ ≤ _ := Nat.mul_le_mul_left 7 (price_floor _)
  obtain ⟨z,hz,unit,cap,eq⟩ := unit_label inv A
  have zcash : 6*(Row314SignBudget.fee*z) ≤ 7*old (buyer c j) := by
    rw [show 6*(Row314SignBudget.fee*z)=3*(Row314SignBudget.fee*(2*z)) by ring]
    exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ cap)).trans cash
  have paid := eq.trans (Row314SignBudget.interval inv below hz unit zcash)
  have hp := labels inv a.odds (2^a.odds*u-1)
  rw [odd_prefix a.odds u hu] at hp
  have X0 : 0<3^a.odds*a.first := Nat.mul_pos (by positivity) ha
  have X : 3^a.odds*u-1=(3^a.odds*a.first-1)+(3^a.odds*a.stride)*j := by
    dsimp [u]; rw [Nat.mul_add,←Nat.mul_assoc]; omega
  rw [X] at hp
  have last := labels inv a.suffix ((3^a.odds*a.first-1)+(3^a.odds*a.stride)*j)
  rw [sound _ _ _ _ _ suffix j] at last
  have begin_ := labels inv 3 (start+step*j)
  rw [sound _ _ _ _ _ head j] at begin_
  exact begin_.trans (last.symm.trans (hp.symm.trans paid))

theorem original (c : Chart) (ok : valid c=true) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer c j)) : ThreeLowPairRank.Q P (buyer c j) := by
  unfold valid at ok
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  have left := pay inv lo j below
  have right := pay inv hi j below
  have B : buyer c j = base c+stride c*j := by simp only [buyer,base,stride]; ring
  change P (buyer c j) ↔ P (9*buyer c j-1)
  rw [B,Nat.mul_add,←Nat.mul_assoc]
  have pos : 0<base c := by unfold base; omega
  have H : 9*base c+9*stride c*j-1=9*base c-1+9*stride c*j := by omega
  rw [H]
  exact left.trans right.symm

theorem actual_guard (c : Chart) (j : ℕ) :
    Row314CommonRank.Guard (2*(c.residue+3^c.depth*j)) := guard_one _

def firstCentre : Chart := ⟨91516518931596674958288082582193955935998092686975945737949454183996590927006016047634502616543558765651453291854921426048636553891659607036596315712990106475703611701868572025963498412710493241649513616889078253577850677978605366280654196221110903804674063382615882849318340587127052165897543580455019205185166780355583738761725976207467072676412631621434370974774807178277680701716281599352200313051307453178157016819076057182189571495803347494694499947753205281287824817385369595055533124207794450505962363455354733718934808627624901942538079220915112578990337758205743067169024032326984618458004402129123955479528196187932684519086044637880839758164143231900681701969939913715458027450786892113986161487038887701589918920469959138481963375028633295992614835338505977000812802494653521452219675154053974085120498436059252130905067172825208,1765,⟨1765,1425,2048,8⟩,⟨1767,1425,2048,8⟩⟩
theorem first_original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer firstCentre j)) :
    ThreeLowPairRank.Q P (buyer firstCentre j) :=
  original firstCentre (by decide +kernel) inv j below
#print axioms actual_guard
#print axioms original
#print axioms first_original
end CollatzConjecture.Row314SharedTritIntervals
