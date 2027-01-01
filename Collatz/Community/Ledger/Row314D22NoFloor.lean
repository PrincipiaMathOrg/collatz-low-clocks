import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.TwoHelperLedgerCuts

namespace CollatzConjecture.Row314D22NoFloor

open RebookedCrossedCuts (separated excludes)
open ThreeHeightSixGateCertificates (Gate)

set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

def caller (u : ℕ) := 528926807602 + 1855425871872*u

private abbrev miss := separated 528926807602 1855425871872

private theorem joint_tests {gs : List Gate} (p : Row314JointCheap.Known gs) :
    gs.all (fun g => decide (miss g.form.constant g.form.slope)) = true := by
  cases p <;> decide +kernel

private theorem interior_tests {rs : List Row314FootInterior.Receipt}
    (p : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (miss r.gate.form.constant r.gate.form.slope)) = true := by
  cases p <;> decide +kernel

private theorem direct_form {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m t, miss a m ∧ n = a+m*t := by
  cases p with
  | gate0 t => exact ⟨31129325362, 19327352832, t, by decide +kernel, rfl⟩
  | gate1 t => exact ⟨102956847922, 57982058496, t, by decide +kernel, rfl⟩
  | gate2 t => exact ⟨64302142258, 57982058496, t, by decide +kernel, rfl⟩
  | gate3 t => exact ⟨132185465650, 77309411328, t, by decide +kernel, rfl⟩
  | gate4 t => exact ⟨810292663090, 463856467968, t, by decide +kernel, rfl⟩
  | gate5 t => exact ⟨14296163122, 9663676416, t, by decide +kernel, rfl⟩
  | gate6 t => exact ⟨655673840434, 463856467968, t, by decide +kernel, rfl⟩
  | gate7 t => exact ⟨83629495090, 57982058496, t, by decide +kernel, rfl⟩
  | gate8 t => exact ⟨501055017778, 463856467968, t, by decide +kernel, rfl⟩
  | gate9 t => exact ⟨678889313074, 463856467968, t, by decide +kernel, rfl⟩
  | gate10 t => exact ⟨833508135730, 463856467968, t, by decide +kernel, rfl⟩
  | gate11 t => exact ⟨524270490418, 463856467968, t, by decide +kernel, rfl⟩
  | gate12 t => exact ⟨136054711090, 77309411328, t, by decide +kernel, rfl⟩

private theorem no_joint (u : ℕ) : ¬ Row314JointCheap.ExtraCheap (caller u) := by
  rintro ⟨gs, known, g, inBook, eq⟩
  exact excludes (of_decide_eq_true (List.all_eq_true.mp (joint_tests known) g inBook)) u eq

theorem no_low (u : ℕ) : ¬ Row314LocalizedFootprints.LowDonors (caller u) := by
  rintro (called|inside|direct|virtual)
  · exact no_joint u (Row314FootCallerCheap.called_in_original called)
  · obtain ⟨rs, p, r, mem, eq⟩ := inside
    exact excludes (of_decide_eq_true (List.all_eq_true.mp (interior_tests p) r mem)) u eq
  · obtain ⟨a,m,t,sep,eq⟩ := direct_form direct
    exact TwoHelperLedgerCuts.different sep u t eq
  · exact no_joint u (Row314VirtualLocalRays.donors_are_extraCheap virtual)

theorem no_floor (u : ℕ) :
    ¬ Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (caller u) := by
  rintro (low|⟨t,eq,_⟩|⟨t,eq,_⟩)
  · exact no_low u low
  · apply TwoHelperLedgerCuts.different (a:=528926807602) (s:=1855425871872)
        (b:=82+288*127) (m:=288*288) (by decide) u t
    change 528926807602 + 1855425871872*u = 82+288*(127+288*t) at eq
    omega
  · apply TwoHelperLedgerCuts.different (a:=528926807602) (s:=1855425871872)
        (b:=82+288*1007) (m:=288*1728) (by decide) u t
    change 528926807602 + 1855425871872*u = 82+288*(1007+1728*t) at eq
    omega

#print axioms no_floor
end CollatzConjecture.Row314D22NoFloor
