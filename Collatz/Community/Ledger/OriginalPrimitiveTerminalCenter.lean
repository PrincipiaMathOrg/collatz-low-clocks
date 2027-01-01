import Collatz.Community.Ledger.OriginalPrimitiveTerminalPartner
import Collatz.Community.Ledger.OriginalSeedClearanceTree

/-! # Positive-center clearance for the terminal-source partner

The binary tree follows ordinary trajectories on whole arithmetic progressions
until they drop below their source. The singleton leaves continue to their
first drop. Strong induction then bounds every later ordinary iterate.
-/
namespace CollatzConjecture.OriginalPrimitiveTerminalCenter

open Function
open OriginalPrimitiveTerminalPartner (center upperCenter)
open private two from Collatz.Community.Ledger.OriginalPrimitiveTwoCenter
local notation "T" => shortcutStep
set_option Elab.async false

private abbrev bound : ℕ := 479250

private abbrev tree := OriginalSeedClearanceTree.tree bound upperCenter 173

open OriginalSeedClearanceTree (fork)

private theorem part_27 : tree 11 27 256 242 2187=true := by decide +kernel
private theorem part_155 : tree 11 155 256 445 729=true := by decide +kernel
private theorem part_91 : tree 11 91 256 263 729=true := by decide +kernel
private theorem part_251 : tree 11 251 256 719 729=true := by decide +kernel
private theorem part_71 : tree 11 71 256 206 729=true := by decide +kernel
private theorem part_167 : tree 11 167 256 479 729=true := by decide +kernel
private theorem part_103 : tree 11 103 256 890 2187=true := by decide +kernel
private theorem part_231 : tree 11 231 256 661 729=true := by decide +kernel
private theorem part_207 : tree 11 207 256 593 729=true := by decide +kernel
private theorem part_47 : tree 11 47 256 137 729=true := by decide +kernel
private theorem part_111 : tree 11 111 256 319 729=true := by decide +kernel
private theorem part_239 : tree 11 239 256 2051 2187=true := by decide +kernel
private theorem part_31 : tree 11 31 256 91 729=true := by decide +kernel
private theorem part_159 : tree 11 159 256 1367 2187=true := by decide +kernel
private theorem part_223 : tree 11 223 256 638 729=true := by decide +kernel
private theorem part_63 : tree 11 63 256 182 729=true := by decide +kernel
private theorem part_191 : tree 11 191 256 1640 2187=true := by decide +kernel
private theorem part_127 : tree 11 127 256 1093 2187=true := by decide +kernel
private theorem part_255 : tree 11 255 256 6560 6561=true := by decide +kernel

private theorem certificate : tree 19 0 1 0 1=true :=
  (fork (by decide +kernel)
    (by decide +kernel)
    (fork (by decide +kernel)
      (by decide +kernel)
      (fork (by decide +kernel)
        (fork (by decide +kernel)
          (by decide +kernel)
          (fork (by decide +kernel)
            (by decide +kernel)
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (fork (by decide +kernel) part_27 part_155)
                (fork (by decide +kernel) part_91 (by decide +kernel)))
              (fork (by decide +kernel)
                (by decide +kernel)
                (fork (by decide +kernel) (by decide +kernel) part_251)))))
        (fork (by decide +kernel)
          (fork (by decide +kernel)
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (by decide +kernel)
                (fork (by decide +kernel) part_71 (by decide +kernel)))
              (fork (by decide +kernel)
                (fork (by decide +kernel) (by decide +kernel) part_167)
                (fork (by decide +kernel) part_103 part_231)))
            (by decide +kernel))
          (fork (by decide +kernel)
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (by decide +kernel)
                (fork (by decide +kernel) (by decide +kernel) part_207))
              (fork (by decide +kernel)
                (fork (by decide +kernel) part_47 (by decide +kernel))
                (fork (by decide +kernel) part_111 part_239)))
            (fork (by decide +kernel)
              (fork (by decide +kernel)
                (fork (by decide +kernel) part_31 part_159)
                (fork (by decide +kernel) (by decide +kernel) part_223))
              (fork (by decide +kernel)
                (fork (by decide +kernel) part_63 part_191)
                (fork (by decide +kernel) part_127 part_255))))))))

theorem bounded {s : ℕ} (small : s≤bound) : ∀ j, T^[j] s<upperCenter :=
  OriginalSeedClearanceTree.bounded (by decide) certificate small

theorem seed_free {s j : ℕ} (_pos : 0<s) (pay : 8*196609*s≤9*center-1) :
    T^[j] s≠9*center-1 := (bounded (s:=s) (by unfold bound center at *;omega) j).ne

set_option maxRecDepth 10000 in
theorem transient {d : ℕ} (dp : 0<d) : T^[d] (9*center-1)≠9*center-1 := by
  change T^[d] upperCenter≠upperCenter
  intro cycle
  have one : T^[298] upperCenter=1 := by decide +kernel
  have laps (i : ℕ) : T^[d*i] upperCenter=upperCenter := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ,iterate_add_apply,cycle,ih]
  have room : 298≤d*298 := Nat.le_mul_of_pos_left _ dp
  have visit : T^[d*298-298] 1=upperCenter := by
    rw [←one,←iterate_add_apply,Nat.sub_add_cancel room,laps]
  have limit:=two (by decide : 1≤2) (d*298-298)
  rw [visit] at limit
  exact (by decide : ¬upperCenter≤2) limit

#print axioms bounded
#print axioms seed_free
#print axioms transient
end CollatzConjecture.OriginalPrimitiveTerminalCenter
