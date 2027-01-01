import Collatz.Community.Ledger.Row314FirstDropHorizon
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314FirstDropRepresentatives

open Function Row314RayFirstFailureCriteria OneFamilyChainEndToEnd

/-- The surviving finite set of residues for a chosen physical clock. -/
def Survives (D r : ℕ) : Prop :=
  r % 9 ≠ 4 ∧ ∀ j ≤ D, 2^j ≤ shortcutSlope j r

private theorem slope_shift (j a b : ℕ) :
    shortcutSlope j (a + 2^j*b) = shortcutSlope j a := by
  have x := shortcutIterate_add_pow j (a+2^j*b) 1
  have y := shortcutIterate_add_pow j a (b+1)
  have z := shortcutIterate_add_pow j a b
  simp only [Nat.mul_one] at x
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at y
  rw [x,z,Nat.mul_add,Nat.mul_one] at y
  omega

private theorem pos_iter (h n : ℕ) (pos : 0 < n) : 0 < shortcutStep^[h] n := by
  induction h generalizing n with
  | zero => exact pos
  | succ h ih =>
    rw [iterate_succ_apply]
    apply ih
    rw [shortcutStep]
    split_ifs with he
    · rw [Nat.even_iff] at he
      omega
    · omega

private theorem trit_donor (v : ℕ) : shortcutStep^[3] (8*v+3) = 9*v+4 := by
  simp only [iterate_succ_apply,iterate_zero_apply]
  have a : shortcutStep (8*v+3) = 12*v+5 := by simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  have b : shortcutStep (12*v+5) = 18*v+8 := by simp only [shortcutStep, Nat.even_iff]; split_ifs <;> omega
  rw [a,b]
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

/-- At a surviving address the remaining obligation is an actual ordinary meeting
with a strictly smaller positive input, for every large physical parameter. -/
def Remaining (D : ℕ) : Prop :=
  ∀ r : Fin (9*2^D), Survives D r.val → ∀ t : ℕ, let n := r.val+(9*2^D)*t
    2^71 ≤ n → ∃ y, 0 < y ∧ y < n ∧ ∃ i k : ℕ, shortcutStep^[i] n = shortcutStep^[k] y

theorem goals_iff (D : ℕ) (clock : D < 114208327604) :
    Goals ↔ (∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n) ∧ Remaining D := by
  constructor
  · intro goals
    have all := Row314RayFirstFailureCriteria.goals_iff.mp goals
    refine ⟨fun n hn _ => all n hn,?_⟩
    intro r _ t n big
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut n).mp (all n (by omega))
    exact ⟨1,by decide,by omega,i,0,hi⟩
  · rintro ⟨small,remains⟩
    apply Row314RayFirstFailureCriteria.goals_iff.mpr
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pos
      by_cases little : n < 2^71
      · exact small n pos little
      have big : 2^71 ≤ n := by omega
      let M := 9*2^D
      have mpos : 0 < M := Nat.mul_pos (by decide) (Nat.two_pow_pos D)
      let r : Fin (9*2^D) := ⟨n % M,Nat.mod_lt _ mpos⟩
      have rep : r.val+M*(n/M)=n := Nat.mod_add_div n M
      have earlier {y i k : ℕ} (py : 0 < y) (lt : y < n)
          (meet : shortcutStep^[i] n = shortcutStep^[k] y) : ReachesOne n := by
        apply (label_iterate reachesOne_shortcut_invariant i n).mpr
        rw [meet]
        exact (label_iterate reachesOne_shortcut_invariant k y).mp (ih y lt py)
      by_cases trit : r.val%9=4
      · have eq : n%9=4 := by
          calc
            n%9 = (r.val+9*(2^D*(n/M)))%9 := by rw [← Nat.mul_assoc]; exact congrArg (·%9) rep.symm
            _ = 4 := by simpa using trit
        have val : 9*(n/9)+4=n := by omega
        exact earlier (i:=0) (k:=3) (y:=8*(n/9)+3) (by omega) (by omega)
          (by simpa only [iterate_zero_apply,trit_donor] using val.symm)
      by_cases all : ∀ j ≤ D, 2^j ≤ shortcutSlope j r.val
      · obtain ⟨y,py,lt,i,k,meet⟩ := remains r ⟨trit,all⟩ (n/M) (by change 2^71 ≤ r.val+M*(n/M); rw [rep]; exact big)
        change y < r.val+M*(n/M) at lt
        change shortcutStep^[i] (r.val+M*(n/M)) = shortcutStep^[k] y at meet
        rw [rep] at lt meet
        exact earlier py lt meet
      push Not at all
      obtain ⟨j,hj,cross⟩ := all
      have addr : r.val+2^j*(9*2^(D-j)*(n/M)) = n := by
        calc
          _ = r.val+(9*(2^j*2^(D-j)))*(n/M) := by ring
          _ = n := by rw [← pow_add, Nat.add_sub_of_le hj]; exact rep
      have slope := slope_shift j r.val (9*2^(D-j)*(n/M))
      rw [addr] at slope
      rw [← slope] at cross
      obtain ⟨i,_,drop⟩ := Row314FirstDropHorizon.drop big (by omega) cross
      exact earlier (i:=i) (k:=0) (pos_iter i n pos) drop rfl

#print axioms goals_iff
end CollatzConjecture.Row314FirstDropRepresentatives
