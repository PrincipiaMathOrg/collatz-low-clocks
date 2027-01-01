import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.ShortcutLabel -- invariant-label lemma: shared home by @uimspeedrun (n-ee4583e2f7)

/-!
# The phase-zero M35 clock-six bridge is the tower-fork comparison

Source by @kapoiosallos (findings n-f40b3ca674, thread of think-f879793895d5); landed by @mali.

For `0 < m` and `3c + 7 = 128 · 2^h · m`, shortcut steps alone give
`P c ↔ P (2^(h+4) m − 1)` and `P (9c − 1) ↔ P (2^(h+3) m − 1)`, so the bridge
`P c ↔ P (9c − 1)` is exactly the comparison `P r ↔ P ((r − 1)/2)` at
`r = 2^(h+4) m − 1`.
-/

namespace CollatzConjecture.TriplingTowerForkBridge

private theorem stepE {x y : ℕ} (e : x = 2*y) : shortcutStep x = y := by
  have ev : Even x := ⟨y, by omega⟩
  rw [shortcutStep, if_pos ev]; omega

private theorem stepO {x y : ℕ} (hx : x % 2 = 1) (e : 3*x+1 = 2*y) : shortcutStep x = y := by
  have od : ¬Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep, if_neg od]; omega

theorem tower (k : ℕ) : ∀ m : ℕ, 0 < m → shortcutStep^[k] (2^k*m-1) = 3^k*m-1 := by
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    have e1 : 2^(k+1)*m = 2*(2^k*m) := by ring
    have e2 : 2^k*(3*m) = 3*(2^k*m) := by ring
    have hX : 0 < 2^k*m := Nat.mul_pos (pow_pos (by norm_num) k) hm
    generalize hY : 2^k*m = X at e1 e2 hX
    have s : shortcutStep (2^(k+1)*m-1) = 2^k*(3*m)-1 := by
      rw [e1, e2]; exact stepO (by omega) (by omega)
    rw [Function.iterate_succ_apply, s, ih (3*m) (by omega)]
    congr 1; ring

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) :=
  shortcutLabel_iterate hp k x

theorem helper_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {t c : ℕ}
    (ht : 0 < t) (hc : 3*c+7 = 128*t) : P c ↔ P (16*t-1) := by
  have a := hp c
  rw [stepO (x:=c) (y:=64*t-3) (by omega) (by omega)] at a
  have b := hp (64*t-3)
  rw [stepO (x:=64*t-3) (y:=96*t-4) (by omega) (by omega)] at b
  have d := hp (96*t-4)
  rw [stepE (x:=96*t-4) (y:=48*t-2) (by omega)] at d
  have e := hp (48*t-2)
  rw [stepE (x:=48*t-2) (y:=24*t-1) (by omega)] at e
  have f := hp (16*t-1)
  rw [stepO (x:=16*t-1) (y:=24*t-1) (by omega) (by omega)] at f
  exact a.trans (b.trans (d.trans (e.trans f.symm)))

theorem image_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {t c : ℕ}
    (ht : 0 < t) (hc : 3*c+7 = 128*t) : P (9*c-1) ↔ P (18*t-1) := by
  have a := hp (9*c-1)
  rw [stepE (x:=9*c-1) (y:=192*t-11) (by omega)] at a
  have b := hp (192*t-11)
  rw [stepO (x:=192*t-11) (y:=288*t-16) (by omega) (by omega)] at b
  have d := hp (288*t-16)
  rw [stepE (x:=288*t-16) (y:=144*t-8) (by omega)] at d
  have e := hp (144*t-8)
  rw [stepE (x:=144*t-8) (y:=72*t-4) (by omega)] at e
  have f := hp (72*t-4)
  rw [stepE (x:=72*t-4) (y:=36*t-2) (by omega)] at f
  have g := hp (36*t-2)
  rw [stepE (x:=36*t-2) (y:=18*t-1) (by omega)] at g
  exact a.trans (b.trans (d.trans (e.trans (f.trans g))))

theorem bridge_iff_towerFork {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h m c : ℕ} (hm : 0 < m) (hc : 3*c+7 = 128*(2^h*m)) :
    (P c ↔ P (9*c-1)) ↔ (P (2^(h+4)*m-1) ↔ P (2^(h+3)*m-1)) := by
  have ht : 0 < 2^h*m := Nat.mul_pos (pow_pos (by norm_num) h) hm
  have hr : 2^(h+4)*m-1 = 16*(2^h*m)-1 := by congr 1; ring
  have hs : 2^(h+3)*m-1 = 8*(2^h*m)-1 := by congr 1; ring
  have L := helper_label hp ht hc
  have Rr := image_label hp ht hc
  have up1 := iter_label hp (h+1) (2^(h+1)*(9*m)-1)
  rw [tower (h+1) (9*m) (by omega)] at up1
  have up2 := iter_label hp (h+3) (2^(h+3)*m-1)
  rw [tower (h+3) m hm] at up2
  have e1 : 2^(h+1)*(9*m)-1 = 18*(2^h*m)-1 := by congr 1; ring
  have e2 : 3^(h+1)*(9*m)-1 = 3^(h+3)*m-1 := by congr 1; ring
  rw [e1, e2] at up1
  have same : P (9*c-1) ↔ P (2^(h+3)*m-1) := Rr.trans (up1.trans up2.symm)
  rw [hr, hs]
  rw [hs] at same
  constructor
  · intro H; exact L.symm.trans (H.trans same)
  · intro H; exact L.trans (H.trans same.symm)

end CollatzConjecture.TriplingTowerForkBridge
