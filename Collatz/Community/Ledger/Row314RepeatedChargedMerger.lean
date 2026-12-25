import Collatz.Community.Ledger.Row314AffineWordReplay
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ChineseRemainder

namespace CollatzConjecture.Row314RepeatedChargedMerger

set_option maxRecDepth 100000

abbrev hi (x : ℕ) := 2187*x-1522

/-- The first ordinary return to this same physical pair. The induced map is
`1222 + 2048k ↦ 49 + 81k`. -/
theorem turn (k : ℕ) :
    shortcutStep^[11] (1222+2048*k)=49+81*k ∧
    shortcutStep^[11] (hi (1222+2048*k))=hi (49+81*k) := by
  constructor
  · exact Row314AffineWordReplay.sound 11 1222 2048 49 81 (by decide +kernel) k
  · have l : hi (1222+2048*k)=2670992+4478976*k := by unfold hi;omega
    have r : hi (49+81*k)=105641+177147*k := by unfold hi;omega
    rw [l,r]
    exact Row314AffineWordReplay.sound 11 _ _ _ _ (by decide +kernel) k

/-- The first simultaneous merger on this charged shape. -/
theorem end_block (k : ℕ) :
    shortcutStep^[18] (204310+262144*k)=shortcutStep^[18] (hi (204310+262144*k)) := by
  have right : hi (204310+262144*k)=446824448+573308928*k := by unfold hi;omega
  rw [right]
  exact (Row314AffineWordReplay.sound 18 204310 262144 5114 6561 (by decide +kernel) k).trans
    (Row314AffineWordReplay.sound 18 _ _ 5114 6561 (by decide +kernel) k).symm

theorem hit {a d r M : ℕ} (unit : Nat.Coprime d M) (pos : 0<M) (small : r<M) :
    ∃ i c, a+d*i=r+M*c := by
  obtain ⟨z,za,zm⟩ := Nat.chineseRemainder unit 0 (r+(M-1)*a)
  obtain ⟨i,eq⟩ := Nat.modEq_zero_iff_dvd.mp za
  rw [eq] at zm
  have tail : (M-1)*a+a=M*a := by rw [←Nat.succ_mul,show (M-1).succ=M by omega]
  have zero : M*a ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M a)
  have phase : d*i+a ≡ r [MOD M] := (zm.add_right a).trans (by
    rw [Nat.add_assoc,tail]
    simpa only [Nat.add_zero] using zero.add_left r)
  change (d*i+a)%M=r%M at phase
  rw [Nat.mod_eq_of_lt small,Nat.add_comm (d*i) a] at phase
  refine ⟨i,(a+d*i)/M,?_⟩
  have eqn := Nat.mod_add_div (a+d*i) M
  rw [phase] at eqn
  exact eqn.symm

/-- Every odd-stride input family has an entire dyadic subprogression for
each prescribed number of successive returns. Both ports meet at the stated clock. -/
theorem all_depths (n a d : ℕ) (unit : Nat.Coprime d 2) :
    ∃ i, ∀ k, let x := a+d*(i+2^(18+11*n)*k)
       shortcutStep^[18+11*n] x=shortcutStep^[18+11*n] (hi x) := by
  induction n generalizing a d with
  | zero =>
    obtain ⟨i,c,eq⟩ := hit (a:=a) (r:=204310) (unit.pow_right 18) (by decide) (by decide)
    refine ⟨i,fun k => ?_⟩
    change shortcutStep^[18] (a+d*(i+262144*k))=shortcutStep^[18] (hi (a+d*(i+262144*k)))
    have addr : a+d*(i+262144*k)=204310+262144*(c+d*k) := by
      calc
        _ = (a+d*i)+262144*(d*k) := by ring
        _ = _ := by rw [eq];ring
    rw [addr]
    exact end_block _
  | succ n ih =>
    obtain ⟨i,c,eq⟩ := hit (a:=a) (r:=1222) (unit.pow_right 11) (by decide) (by decide)
    have odd : Nat.Coprime (81*d) 2 := Nat.Coprime.mul_left (by decide) unit
    obtain ⟨j,child⟩ := ih (49+81*c) (81*d) odd
    refine ⟨i+2048*j,fun k => ?_⟩
    let t := j+2^(18+11*n)*k
    have depth : 18+11*(n+1)=(18+11*n)+11 := by omega
    have addr : a+d*(i+2048*j+2^(18+11*(n+1))*k)=1222+2048*(c+d*t) := by
      rw [depth,pow_add]
      calc
        _ = (a+d*i)+2048*(d*t) := by dsimp [t];ring
        _ = _ := by rw [eq];ring
    have target : 49+81*(c+d*t)=49+81*c+81*d*t := by ring
    dsimp only
    rw [addr,depth]
    let steps := 18+11*n
    change shortcutStep^[steps+11] _ = shortcutStep^[steps+11] _
    simp only [Function.iterate_add_apply shortcutStep steps 11,(turn _).1,(turn _).2,target]
    exact child k

#print axioms turn
#print axioms end_block
#print axioms all_depths
end CollatzConjecture.Row314RepeatedChargedMerger
