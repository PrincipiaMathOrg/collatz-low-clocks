import Collatz.Community.Ledger.HeightOneInverseWordPhysicalWord
import Collatz.Community.Ledger.HeightOneInverseWordOriginalLine

namespace CollatzConjecture.HeightOneInverseWordOriginalClock
open HeightOneInverseWordAffine HeightOneInverseWordTail HeightOneInverseWordLengthBound
open HeightOneInverseWordPhysicalWord HeightOneInverseWordPhysicalGap HeightOneInverseWordUnits

private theorem zeros (j:ℕ) : (List.replicate j false).count true=0 := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ,ih]

/-- Clock bound on the two actual trajectories, with the explicit normalized spread and original odd budgets. -/
theorem actual_clock (h X Y i k:ℕ) (a b:ℚ) (apos:0≤a) (bpos:0≤b)
    (ux:X%3≠0) (uy:Y%3≠0) (separate:(shortcutStep^[h]) X≠(shortcutStep^[h]) Y)
    (raw:a*(((shortcutStep^[h]) X:ℚ)+1)-b*(((shortcutStep^[h]) Y:ℚ)+1)=3708)
    (sa:3*a=3^i) (sb:3*b=3^k)
    (budget:odds (orbitWord h X)+odds (orbitWord h Y)≤53)
    (l:a*3^odds (orbitWord h X)≤3^29) (u:b*3^odds (orbitWord h Y)≤3^29)
    (fund:(2:ℚ)^h*|3708-a*weight (orbitWord h X)+b*weight (orbitWord h Y)|≤96645817932237) :
    h≤2699 := by
  suffices lim:(orbitWord h X).length≤2699 by simpa using lim
  apply relative_clock (orbitWord h X) (orbitWord h Y) (by simp) budget
  intro front j tail cut
  obtain ⟨p,q,v,w,same,px,qy⟩:=split_tick_stretch front tail j _ _ (by simp) cut
  let e:=List.replicate j false
  have hl:=cut_orbit p (e++v) h X px
  have hr:=cut_orbit q (e++w) h Y qy
  have xl:=reverse_orbit p.length ((shortcutStep^[(e++v).length]) X)
  have yr:=reverse_orbit q.length ((shortcutStep^[(e++w).length]) Y)
  rw [←hl.1,hl.2] at xl
  rw [←hr.1,hr.2] at yr
  have gap:=at_physical_prefix p q same _ _ _ _ i k a b raw sa sb xl yr
    (iterate_unit _ _ ux) (iterate_unit _ _ uy) separate hl.2 hr.2
  apply run_at_affordable_prefix p q v w j same a b apos bpos gap
  · rw [px] at l
    simpa [odds,List.count_append,zeros] using l
  · rw [qy] at u
    simpa [odds,List.count_append,zeros] using u
  · have clk:(p++(List.replicate j false++v)).length=h := by rw [←px];simp
    rw [px,qy] at fund
    rwa [clk]

#print axioms actual_clock
end CollatzConjecture.HeightOneInverseWordOriginalClock
