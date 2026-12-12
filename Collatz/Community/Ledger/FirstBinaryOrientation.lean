import Collatz.Community.Ledger.PhysicalBinaryWindow
import Collatz.Community.Ledger.SparseBinaryDiagonal

namespace CollatzConjecture.FirstBinaryOrientation
open private Certificate Certificate.leaf Certificate.two Certificate.three verify verify_sound from Collatz.Community.Ledger.PhysicalBinaryWindow
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

abbrev Before (P : ℕ → Prop) (u : ℕ) := ∀ v : ℕ, 0<v → v<u → PhysicalBinaryWindow.Edge P v
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- The 8/9 global bound at a strictly earlier price. -/
theorem paid {u n : ℕ} (cash : Before P u) (hn : 0<n) (fee : 8*(n+1)<9*u) : P n ↔ P 1 :=
  PhysicalBinaryWindow.labels_through hp n (fun v pos h => cash v pos (by omega)) n hn le_rfl

private def eight_oneData : Certificate :=
 (Certificate.two (Certificate.leaf true "" "BBAAAA") (Certificate.two (Certificate.two (Certificate.two (Certificate.leaf true "" "BBAAABBj") (Certificate.two (Certificate.leaf true "" "BBAAABBAPPababbbpBBjA") (Certificate.leaf true "" "BBAAABBABA"))) (Certificate.leaf true "" "BBAAAp")) (Certificate.leaf true "" "BBAAABA")))

omit hp in
private theorem eight_oneCheck : verify 9 (8,9) (72,80) eight_oneData = true := by decide +kernel

theorem eight_one (k : ℕ) (cash : Before P (8*k+9)) : P (4*(8*k+9)-1) ↔ P 1 := by
  have compare := verify_sound hp eight_oneData 9 (8,9) (72,80) eight_oneCheck k
  change PhysicalBinaryWindow.Window P 9 (72*k+80) →
    (P (8*k+9) ↔ P (4*(8*k+9)-1)) at compare
  have pair := compare (fun v pos fee => cash v pos (by omega))
  exact pair.symm.trans (paid hp cash (by omega) (by omega))

private def twentyfour_thirteenData : Certificate :=
 (Certificate.two (Certificate.two (Certificate.leaf true "" "BBAABAA") (Certificate.two (Certificate.leaf true "" "BBAABABBbbPBBBbbbPBBBBbbbbababbbpBBAAAABBBb") (Certificate.two (Certificate.leaf true "" "BBAABABABaabbPBBBABbabbbababbbpBBAAAABBAB") (Certificate.leaf true "" "BBAABABAA")))) (Certificate.leaf true "" "BBAABBbbbpBBbb"))

omit hp in
private theorem twentyfour_thirteenCheck : verify 9 (24,13) (216,116) twentyfour_thirteenData = true := by decide +kernel

theorem twentyfour_thirteen (k : ℕ) (cash : Before P (24*k+13)) : P (4*(24*k+13)-1) ↔ P 1 := by
  have compare := verify_sound hp twentyfour_thirteenData 9 (24,13) (216,116) twentyfour_thirteenCheck k
  change PhysicalBinaryWindow.Window P 9 (216*k+116) →
    (P (24*k+13) ↔ P (4*(24*k+13)-1)) at compare
  have pair := compare (fun v pos fee => cash v pos (by omega))
  exact pair.symm.trans (paid hp cash (by omega) (by omega))

private def seventytwo_twentynineData : Certificate :=
 (Certificate.leaf true "" "BBAABbbPBBBbbbPBBBBbbbbabbbpBBAABAA")

omit hp in
private theorem seventytwo_twentynineCheck : verify 9 (72,29) (648,260) seventytwo_twentynineData = true := by decide +kernel

theorem seventytwo_twentynine (k : ℕ) (cash : Before P (72*k+29)) : P (4*(72*k+29)-1) ↔ P 1 := by
  have compare := verify_sound hp seventytwo_twentynineData 9 (72,29) (648,260) seventytwo_twentynineCheck k
  change PhysicalBinaryWindow.Window P 9 (648*k+260) →
    (P (72*k+29) ↔ P (4*(72*k+29)-1)) at compare
  have pair := compare (fun v pos fee => cash v pos (by omega))
  exact pair.symm.trans (paid hp cash (by omega) (by omega))


private theorem lower_self {U : ℕ} (cash : Before P U) (s w : ℕ) (hw : 0<w) (hu : 2^s*w≤U) :
    P (4*(2^s*w)-1) ↔ P (4*w-1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    let v := 2^s*w
    have vp : 0<v := Nat.mul_pos (by positivity) hw
    have vu : v<U := by
      rw [show 2^(s+1)*w=2*v by dsimp [v]; ring] at hu
      omega
    have edge := cash v vp vu
    change P (4*v-1) ↔ P (8*v-1) at edge
    rw [show 4*(2^(s+1)*w)=8*v by dsimp [v]; ring]
    exact edge.symm.trans (ih (by change v≤U; omega))

theorem high_grade (d w : ℕ) (hw : 0<w) (cash : Before P (2^(d+2)*w)) :
    P (4*(2^(d+2)*w)-1) ↔ P 1 := by
  apply (lower_self hp cash (d+2) w hw le_rfl).trans
  apply paid hp cash (by omega)
  have one : 1≤2^d := Nat.one_le_pow _ _ (by decide)
  have size := Nat.mul_le_mul_right w one
  rw [show 2^(d+2)*w=4*(2^d*w) by ring]
  omega

private theorem to_one (i n : ℕ) (h : shortcutStep^[i] n=1) : P n ↔ P 1 := by
  have inv (j x : ℕ) : P x ↔ P (shortcutStep^[j] x) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      exact (hp x).trans (ih _)
  exact h ▸ inv i n

/-- Among grade-zero candidates the only potentially reversed first failure
has parameter 53 modulo 72. -/
theorem odd_unit_except {u : ℕ} (near : u%4=1) (unit : u%3≠0) (other : u%72≠53)
    (cash : Before P u) : P (4*u-1) ↔ P 1 := by
  by_cases one : u=1
  · subst u
    exact to_one hp 5 3 (by decide)
  by_cases r8 : u%8=1
  · obtain ⟨k,rfl⟩ : ∃ k, u=8*k+9 := ⟨(u-9)/8,by omega⟩
    exact eight_one hp k cash
  by_cases r24 : u%24=13
  · obtain ⟨k,rfl⟩ : ∃ k, u=24*k+13 := ⟨u/24,by omega⟩
    exact twentyfour_thirteen hp k cash
  by_cases r29 : u%72=29
  · obtain ⟨k,rfl⟩ : ∃ k, u=72*k+29 := ⟨u/72,by omega⟩
    exact seventytwo_twentynine hp k cash
  have r5 : u%72=5 := by omega
  obtain ⟨k,rfl⟩ : ∃ k, u=72*k+5 := ⟨u/72,by omega⟩
  have comp := SparseBinaryDiagonal.lower_of_smaller hp k (by
    simpa only [SparseBinaryDiagonal.Earlier, SparsePhysicalBinary.wallet, Nat.add_comm] using cash)
  change P (5+72*k) ↔ P (4*(5+72*k)-1) at comp
  rw [Nat.add_comm 5] at comp
  apply comp.symm.trans
  by_cases zero : k=0
  · subst k
    exact to_one hp 4 5 (by decide)
  · exact paid hp cash (by omega) (by omega)

end CollatzConjecture.FirstBinaryOrientation
