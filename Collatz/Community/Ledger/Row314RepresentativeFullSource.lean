import Collatz.Community.Ledger.Row314Raw53RepresentativeTable
import Collatz.Community.Ledger.Row314Legacy66OriginalClient

namespace CollatzConjecture.Row314RepresentativeFullSource
open Row314Raw53Original6696 (Guard guards)
open Row314Raw53NativePhases (raw)
open Row314Raw53RepresentativeTable (entry shapes Settled)

private abbrev lastFirst := 4622956448292200
private abbrev lastStep := 9007199254740992

/-- Split on each actual guard. At the end exactly one binary progression remains. -/
def complete : List Guard → ℕ → ℕ → Bool
  | [], a, m => decide (a=lastFirst ∧ m=lastStep)
  | g::gs, a, m =>
    if g.nativeRow.2.2=2*m then
      if g.nativeRow.2.1=a then complete gs (a+m) (2*m)
      else if g.nativeRow.2.1=a+m then complete gs a (2*m)
      else false
    else false

private theorem halves (F : ℕ → Prop) (a m : ℕ) (even : ∀ k, F (a+(2*m)*k))
    (odd : ∀ k, F ((a+m)+(2*m)*k)) (t : ℕ) : F (a+m*t) := by
  have div := Nat.mod_add_div t 2
  by_cases z : t%2=0
  · obtain ⟨k,h⟩ : ∃ k, t=2*k := ⟨t/2,by omega⟩
    rw [h,show a+m*(2*k)=a+(2*m)*k by ring]
    exact even k
  · obtain ⟨k,h⟩ : ∃ k, t=1+2*k := ⟨t/2,by omega⟩
    rw [h,show a+m*(1+2*k)=(a+m)+(2*m)*k by ring]
    exact odd k

theorem route (F : ℕ → Prop) (gs : List Guard) (a m : ℕ)
    (ok : complete gs a m=true)
    (members : ∀ g∈gs, ∀ k, F (raw g.nativeRow k))
    (tail : ∀ k, F (lastFirst+lastStep*k)) (t : ℕ) : F (a+m*t) := by
  induction gs generalizing a m t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    exact tail t
  | cons g gs ih =>
    have hit := members g (List.mem_cons_self ..)
    have rest : ∀ e∈gs, ∀ k, F (raw e.nativeRow k) := fun e he => members e (List.mem_cons_of_mem _ he)
    change ∀ k, F (g.nativeRow.2.1+g.nativeRow.2.2*k) at hit
    simp only [complete] at ok
    split at ok
    · rename_i stride
      rw [stride] at hit
      split at ok
      · rename_i low
        rw [low] at hit
        exact halves F a m hit (fun j => ih _ _ ok rest j) t
      · split at ok
        · rename_i high
          rw [high] at hit
          exact halves F a m (fun j => ih _ _ ok rest j) hit t
        · contradiction
    · contradiction

theorem table : complete guards 0 1=true := by decide +kernel

/-- The high-run purchase spends Below at precisely the same buyer as the marked source. -/
theorem high {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (Row314RegisteredCarryCharts.buyer (lastFirst+lastStep*k))) :
    ThreeLowPairRank.Q P (Row314RegisteredCarryCharts.buyer (lastFirst+lastStep*k)) := by
  apply Row314Legacy66OriginalClient.of_residue (u:=14923+16384*(321148848+1162261467*(lastFirst+lastStep*k))) _ inv below
  unfold lastFirst lastStep
  omega

/-- Settlement of the 22 priced comparisons discharges every natural lift of the full run-one tube. -/
theorem full_source (settled : ∀ p∈shapes, Settled p) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*j))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*j)) := by
  by_cases off : j%1162261467≠321148848
  · exact Row314RunOneSourceOriginalClient.off_phase j off inv below
  · obtain ⟨s,rfl⟩ : ∃ s, j=321148848+1162261467*s := ⟨j/1162261467,by omega⟩
    let F := fun t => Row314CommonRank.Below Row314CriticalOriginal.old P (Row314RegisteredCarryCharts.buyer t) →
      ThreeLowPairRank.Q P (Row314RegisteredCarryCharts.buyer t)
    have all : F (0+1*s) := route F guards 0 1 table (by
      intro g member k prior
      have bought := Row314Raw53RepresentativeTable.all_signed_original settled g member k inv
      rw [Row314Raw53Original6696.same_buyer g member] at bought
      exact bought prior) (fun k => high inv k) s
    exact (show F s by simpa only [Nat.one_mul,Nat.zero_add] using all) below

#print axioms route
#print axioms table
#print axioms high
#print axioms full_source
end CollatzConjecture.Row314RepresentativeFullSource
