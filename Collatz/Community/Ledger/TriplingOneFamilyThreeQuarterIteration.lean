import Collatz.Community.Ledger.TriplingOneFamilyEvenMergers

namespace CollatzConjecture.TriplingOneFamilyThreeQuarterIteration
set_option maxHeartbeats 4000000
open TriplingProfile214 TriplingAffineRoute TriplingOneFamilyEvenMergers
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem ordinary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (w : List ℕ) (a b : Form) (h : follow (fun _ => false) a w = some b) (j : ℕ) :
    P (value a j) ↔ P (value b j) := by
  exact walk_label hp (by simp) w a b h

/-- Both ordinary paths preserve the physical comparison in both directions. -/
theorem transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Q P (10+144*(262144*j)) ↔ Q P (10+144*(196608*j)) := by
  have low := ordinary hp [1, 2, 1, 1, 1, 2, 0, 0, 3, 0] (10,37748736) (10,28311552) (by decide +kernel) j
  have high := ordinary hp [2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 3, 0, 0, 0, 3, 0, 0, 3, 0, 3, 3, 0, 0, 3, 3, 0, 0, 0, 3, 3, 0, 3] (89,254803968) (89,339738624) (by decide +kernel) j
  unfold Q
  change (P (10+37748736*j) ↔ P (10+28311552*j)) at low
  change (P (89+254803968*j) ↔ P (89+339738624*j)) at high
  have e1 : 10+144*(262144*j)=10+37748736*j := by ring
  have e2 : 10+144*(196608*j)=10+28311552*j := by ring
  rw [e1,e2,show 9*(10+37748736*j)-1=89+339738624*j by omega,
    show 9*(10+28311552*j)-1=89+254803968*j by omega]
  exact iff_congr low high.symm

private theorem labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n x : ℕ) :
    P x ↔ P (iter n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (by simpa only [stepN_eq] using hp x : P x ↔ P (stepN x)).trans (ih (stepN x))

/-- Both ordinary words at the base have length twenty-nine. -/
theorem base {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Q P (10+144*(21626880+67108864*z)) := by
  apply (target_pair hp _).mpr
  let u := 5+72*21626880
  have point : iter 29 u=iter 29 (81*u) := by decide +kernel
  have slope : derivative 29 u=81*derivative 29 (81*u) := by decide +kernel
  have meet := lift_meet (D:=72*67108864) (by decide : 2^29 ∣ 72*67108864) point slope z
  have eq : 5+72*(21626880+67108864*z)=u+72*67108864*z := by dsimp [u]; ring
  rw [eq]
  have left := labels hp 29 (u+72*67108864*z)
  have right := labels hp 29 (81*(u+72*67108864*z))
  rw [meet] at left
  exact left.trans right.symm

theorem iterated {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w : ℕ) :
    Q P (10+144*(131072*4^h*w)) ↔ Q P (10+144*(131072*3^h*w)) := by
  induction h generalizing w with
  | zero => simp
  | succ h ih =>
    have first := transfer hp (2*4^h*w)
    have left : 131072*4^(h+1)*w=262144*(2*4^h*w) := by rw [pow_succ]; ring
    have mid : 196608*(2*4^h*w)=131072*4^h*(3*w) := by ring
    have right : 131072*3^(h+1)*w=131072*3^h*(3*w) := by rw [pow_succ]; ring
    rw [left,right,first,mid]
    exact ih (3*w)

theorem at_every_height {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h w : ℕ)
    (phase : (3^h*w)%512=165) : Q P (10+144*(131072*4^h*w)) := by
  apply (iterated hp h w).mpr
  have form : 131072*(3^h*w)=21626880+67108864*((3^h*w)/512) := by omega
  rw [Nat.mul_assoc,form]
  exact base hp _

#print axioms transfer
#print axioms base
#print axioms iterated
#print axioms at_every_height
end CollatzConjecture.TriplingOneFamilyThreeQuarterIteration
