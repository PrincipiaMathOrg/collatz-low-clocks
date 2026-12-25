import Collatz.Community.Ledger.Lower16SiblingWallet

/-!
# Node 1156: the marked lower-H16 buyer closed at z ≡ 147 (mod 1024) and on the paid mask

Part `lean-300f1835038f` (dry run 5075280643a4469f9437b806439fc55a), notes `n-9f85504079`, `n-be3decde4d`.

On the original lower-H16 chart, the only possibly discounted buyer is
`B z = 2223208050643090 + 5135673858195456 z` (`Lower16SiblingPaths.B`).
`Lower16SiblingWallet.siblings` shows that an actual original mark of `B z`
(`HeavyLockOriginalPrice.Mark`) also marks the two strictly smaller own-one primitive
terminals `D z`, `F z` of selected node 1156. `Lower16SiblingWallet.pay` then buys
`Q P (B z)` from `Below (cost extra) P (B z)` at the *literal* integer weight (marked
weight = physical value) on every dyadic cylinder `r + 2^h z` that the D/F path checker
`Lower16SiblingPaths.accepts r h` admits.

This file applies that purchase:

* `marked_phase147`: at every `z = 147 + 1024 w`, the phase of `n-9f85504079`;
* `pay_lift` / `pay_mod`: an accepted cylinder closes every finer cylinder, so for
  example each of the 1024 residues `r < 2^20` with `r % 1024 = 147` is closed at clock 20
  (`marked_mask20_phase147`);
* `gains`: the eleven minimal cylinders up to clock 12 (17 classes mod 4096: the
  `1493 - 1476` of `n-9f85504079`) where D/F close `B` and the ordinary contact does not.
  `gains_accepted` and `gains_not_ordinary` are kernel decisions, and `marked_gains` is
  the closure on all of them.

Explicit inputs: the actual `Mark` of `B` and the `Below` hypothesis at the actual weight
`cost extra`, exactly as in `Lower16SiblingWallet.pay`. Not proved here: the full
432875/2^20 count (only the cylinders listed are certified), and the unmarked branch.
-/

namespace CollatzConjecture.Lower16SiblingPhase147
open Lower16SiblingPaths (B D F accepts pool)
open NativeUpperPathAPI (value upper check Q)
open Row314CommonRank (Below)
open HeavyLockOriginalPrice (Mark cost)
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- The marked node-1156 buyer is closed on the whole phase `z = 147 + 1024 w`. -/
theorem marked_phase147 {extra : ℕ → Prop} (w : ℕ)
    (mark : Mark extra (value B (147 + 1024 * w)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below (cost extra) P (value B (147 + 1024 * w))) :
    Q P (value B (147 + 1024 * w)) := by
  rw [show (1024 : ℕ) = 2 ^ 10 by norm_num] at mark below ⊢
  exact Lower16SiblingWallet.pay Lower16SiblingPaths.first w mark inv below

/-- An accepted cylinder `r + 2^h ·` closes every finer cylinder `r + 2^h k + 2^h' ·`. -/
theorem pay_lift {extra : ℕ → Prop} {r h : ℕ} (ok : accepts r h = true) {k h' : ℕ}
    (le : h ≤ h') (z : ℕ)
    (mark : Mark extra (value B (r + 2 ^ h * k + 2 ^ h' * z)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below (cost extra) P (value B (r + 2 ^ h * k + 2 ^ h' * z))) :
    Q P (value B (r + 2 ^ h * k + 2 ^ h' * z)) := by
  have e : r + 2 ^ h * k + 2 ^ h' * z = r + 2 ^ h * (k + 2 ^ (h' - h) * z) := by
    have p : (2 : ℕ) ^ h' = 2 ^ h * 2 ^ (h' - h) := by
      rw [← pow_add]; congr 1; omega
    rw [p]; ring
  rw [e] at mark below ⊢
  exact Lower16SiblingWallet.pay ok _ mark inv below

/-- Residue form: if `r' ≡ r (mod 2^h)` and `accepts r h`, then the marked buyer is
closed on the cylinder `r' + 2^h' ·` for every `h' ≥ h`. -/
theorem pay_mod {extra : ℕ → Prop} {r h : ℕ} (ok : accepts r h = true) {r' h' : ℕ}
    (hr : r' % 2 ^ h = r) (le : h ≤ h') (z : ℕ)
    (mark : Mark extra (value B (r' + 2 ^ h' * z)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below (cost extra) P (value B (r' + 2 ^ h' * z))) :
    Q P (value B (r' + 2 ^ h' * z)) := by
  have e : r' = r + 2 ^ h * (r' / 2 ^ h) := by
    rw [← hr]; exact (Nat.mod_add_div r' (2 ^ h)).symm
  rw [e] at mark below ⊢
  exact pay_lift ok le z mark inv below

/-- The 20-bit mask entries above the phase 147: every `r` with `r % 1024 = 147`
(in particular the 1024 residues below `2^20`) is closed at clock 20. -/
theorem marked_mask20_phase147 {extra : ℕ → Prop} {r : ℕ} (hr : r % 1024 = 147) (z : ℕ)
    (mark : Mark extra (value B (r + 2 ^ 20 * z)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below (cost extra) P (value B (r + 2 ^ 20 * z))) :
    Q P (value B (r + 2 ^ 20 * z)) :=
  pay_mod Lower16SiblingPaths.first (by norm_num [hr]) (by norm_num) z mark inv below

/-- The eleven minimal dyadic cylinders `(r, h)`, `h ≤ 12`, where the two marked siblings
D, F close B but the ordinary contact does not (17 residue classes mod 4096). -/
def gains : List (ℕ × ℕ) :=
  [(147,10),(1540,11),(1765,11),(1939,11),
   (748,12),(1829,12),(2052,12),(2277,12),(2451,12),(3879,12),(3891,12)]

theorem gains_accepted : gains.all (fun c => accepts c.1 c.2) = true := by decide +kernel

theorem gains_not_ordinary :
    gains.all (fun c => !(check pool c.1 c.2 (upper B) B [])) = true := by decide +kernel

/-- The marked buyer is closed on all eleven paid cylinders. -/
theorem marked_gains {extra : ℕ → Prop} {c : ℕ × ℕ} (mem : c ∈ gains) (z : ℕ)
    (mark : Mark extra (value B (c.1 + 2 ^ c.2 * z)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below (cost extra) P (value B (c.1 + 2 ^ c.2 * z))) :
    Q P (value B (c.1 + 2 ^ c.2 * z)) :=
  Lower16SiblingWallet.pay (List.all_eq_true.mp gains_accepted c mem) z mark inv below

#print axioms marked_phase147
#print axioms pay_lift
#print axioms pay_mod
#print axioms marked_mask20_phase147
#print axioms gains_accepted
#print axioms gains_not_ordinary
#print axioms marked_gains
end CollatzConjecture.Lower16SiblingPhase147
