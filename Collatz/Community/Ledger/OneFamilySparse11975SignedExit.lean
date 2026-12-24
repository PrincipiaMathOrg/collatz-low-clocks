import Collatz.Community.Ledger.OneFamilySparse11975Section

namespace CollatzConjecture.OneFamilySparse11975SignedExit
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse11975Section
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private along outside from Collatz.Community.Ledger.OneFamilySparseSingleSurvivor

private theorem label {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m))
    {a b h : ℕ} (path : shortcutStep^[h] a=b) : P a ↔ P b :=
  (along inv h a).trans (Iff.of_eq (congrArg P path))

private theorem raw_ports {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m)) (w : ℕ) :
    Q P (rawBuyer w) ↔ (P (3*(4061+6561*w)-5) ↔ P (81*(4061+6561*w)-160)) := by
  have a := row 1459594 2359296 18 12178 19683 w (by decide) (by decide +kernel)
  have b := row 13136345 21233664 18 328781 531441 w (by decide) (by decide +kernel)
  have l : P (rawBuyer w) ↔ P (3*(4061+6561*w)-5) := by
    change P (1459594+2359296*w) ↔ _
    exact (label inv a).trans (Iff.of_eq (congrArg P (by omega)))
  have r : P (9*rawBuyer w-1) ↔ P (81*(4061+6561*w)-160) := by
    rw [show 9*rawBuyer w-1=13136345+21233664*w by dsimp [rawBuyer];omega]
    exact (label inv b).trans (Iff.of_eq (congrArg P (by omega)))
  change (P (rawBuyer w) ↔ P (9*rawBuyer w-1)) ↔ _
  exact ⟨fun q => l.symm.trans (q.trans r),fun q => l.trans (q.trans r.symm)⟩

private theorem triple {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m)) (a : ℕ)
    (pos : 0<a) : P (8*a-5) ↔ P (9*a-5) := by
  have t := row 3 8 3 4 9 (a-1) (by decide) (by decide +kernel)
  rw [show 8*a-5=3+8*(a-1) by omega,show 9*a-5=4+9*(a-1) by omega]
  exact label inv t

private theorem triples {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m)) (h a : ℕ)
    (pos : 0<a) : P (8^h*a-5) ↔ P (9^h*a-5) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    have t := triple inv (8^h*a) (Nat.mul_pos (Nat.pow_pos (by decide : 0<8)) pos)
    have more := ih (9*a) (Nat.mul_pos (by decide) pos)
    rw [show 9*(8^h*a)=8^h*(9*a) by ac_rfl] at t
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using t.trans more

/-- At each 6+3s return compatible with X=15 mod16 the actual raw ports meet. -/
theorem common_exit {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m))
    (w s u z : ℕ) (pos : 0<u) (cofactor : 4061+6561*w=64*(8^s*u))
    (unit : 243*(9^s*u)=15+16*z) : Q P (rawBuyer w) := by
  apply (raw_ports inv w).mpr
  rw [cofactor]
  let A := 8^s*u
  let D := 9^s*u
  have a : 0<A := Nat.mul_pos (Nat.pow_pos (by decide : 0<8)) pos
  have d : 0<D := Nat.mul_pos (Nat.pow_pos (by decide : 0<9)) pos
  have bridgeL : P (192*A-5) ↔ P (192*D-5) := by
    simpa only [A,D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using triples inv s (192*u) (by omega)
  have bridgeR : P (162*A-5) ↔ P (162*D-5) := by
    simpa only [A,D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using triples inv s (162*u) (by omega)
  have evens := row 0 32 5 0 1 (162*A-5) (by decide) (by decide +kernel)
  have right0 : P (81*(64*A)-160) ↔ P (162*A-5) := by
    have e : 81*(64*A)-160=0+32*(162*A-5) := by omega
    rw [e]
    simpa using label inv evens
  have low := row 187 192 6 238 243 (D-1) (by decide) (by decide +kernel)
  have high := row 157 162 1 236 243 (D-1) (by decide) (by decide +kernel)
  have low' : P (192*D-5) ↔ P (243*D-5) := by
    rw [show 192*D-5=187+192*(D-1) by omega,show 243*D-5=238+243*(D-1) by omega]
    exact label inv low
  have high' : P (162*D-5) ↔ P (243*D-7) := by
    rw [show 162*D-5=157+162*(D-1) by omega,show 243*D-7=236+243*(D-1) by omega]
    exact label inv high
  have leftEnd := label inv (row 10 16 4 2 3 z (by decide) (by decide +kernel))
  have rightEnd := label inv (row 8 16 4 2 3 z (by decide) (by decide +kernel))
  have congruence : 243*D=15+16*z := unit
  have meeting : P (243*D-5) ↔ P (243*D-7) := by
    rw [show 243*D-5=10+16*z by omega,show 243*D-7=8+16*z by omega]
    exact leftEnd.trans rightEnd.symm
  change P (3*(64*A)-5) ↔ P (81*(64*A)-160)
  rw [show 3*(64*A)-5=192*A-5 by omega]
  exact bridgeL.trans (low'.trans (meeting.trans (high'.symm.trans (bridgeR.symm.trans right0.symm))))

/-- The initial g=3 member of the second unit family has a separate 17-step merger. -/
theorem initial_three {P : ℕ → Prop} (inv : ∀ m,P m ↔ P (shortcutStep m))
    (w k : ℕ) (cofactor : 4061+6561*w=8*(1245+16384*k)) : Q P (rawBuyer w) := by
  apply (raw_ports inv w).mpr
  rw [cofactor]
  have a := row 29875 393216 17 1496 19683 k (by decide) (by decide +kernel)
  have b := row 806600 10616832 17 1496 19683 k (by decide) (by decide +kernel)
  rw [show 3*(8*(1245+16384*k))-5=29875+393216*k by omega]
  rw [show 81*(8*(1245+16384*k))-160=806600+10616832*k by omega]
  exact (label inv a).trans (label inv b).symm

#print axioms common_exit
#print axioms initial_three
end CollatzConjecture.OneFamilySparse11975SignedExit
