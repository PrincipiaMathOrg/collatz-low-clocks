/- Generic receipt lemmas for the R=329 forest bridge: Interior /
   Called / Floor127 / Direct catalogue receipts into
   Floor LowDonors.  Payload/method: kelvinleung component method,
   R=329 cover n-a00d1bf322.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329ForestAssembly
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314StratifiedPrice

namespace CollatzConjecture.R329ForestBridge

open R329Forest
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

/-- `(a + s*z) % y = a % y` when `y ∣ s` (via `s % y = 0`). -/
theorem mod_of_slope {a s y : Nat} (hs : s % y = 0) (z : Nat) :
    (a + s * z) % y = a % y := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hs
  rw [hq, Nat.mul_assoc]
  exact Nat.add_mul_mod_self_left a y (q * z)

/-- Interior receipt: gate residue match gives JointInterior Donors. -/
theorem interior_floor {rs : List Row314FootInterior.Receipt}
    {r : Row314FootInterior.Receipt}
    (tag : Row314JointInterior.PathData rs) (mem : r ∈ rs)
    {x y : Nat}
    (hform : r.gate.form.constant = x ∧ r.gate.form.slope = y)
    {f : Form} {z : Nat}
    (h1 : f.1 % y = x % y) (h2 : f.2 % y = 0) :
    Floor LowDonors (eval f z) := by
  refine Or.inl (Or.inr (Or.inl ⟨rs, tag, r, mem, ?_⟩))
  show eval f z % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope
  rw [hform.1, hform.2]
  unfold eval
  rw [mod_of_slope h2 z]
  exact h1

/-- Called receipt: helper is a cheap gate value at `u + m*z` whose
    paired caller value is Foot via a companion book gate. -/
theorem called_floor
    {caller : ThreeHeightSixGateCertificates.Form}
    {gs : List ThreeHeightSixGateCertificates.Gate}
    (paired : Row314FootCallerCheap.Paired caller gs)
    {g : ThreeHeightSixGateCertificates.Gate} (mem : g ∈ gs)
    {fgs : List ThreeHeightSixGateCertificates.Gate}
    (book : Row314FootRank.CompanionBook fgs)
    {fg : ThreeHeightSixGateCertificates.Gate} (fmem : fg ∈ fgs)
    {x y cx cs fx fy : Nat}
    (hg : g.form.constant = x ∧ g.form.slope = y)
    (hc : caller.constant = cx ∧ caller.slope = cs)
    (hfg : fg.form.constant = fx ∧ fg.form.slope = fy)
    {f : Form} {z u m : Nat}
    (h1 : f.1 = x + y * u) (h2 : f.2 = y * m)
    (h3 : (cx + cs * u) % fy = fx % fy) (h4 : (cs * m) % fy = 0) :
    Floor LowDonors (eval f z) := by
  have hfoot : Row314FootRank.Foot
      (ThreeHeightSixGateCertificates.value caller (u + m * z)) := by
    refine ⟨fgs, book, fg, fmem, ?_⟩
    show ThreeHeightSixGateCertificates.value caller (u + m * z) %
        fg.form.slope = fg.form.constant % fg.form.slope
    rw [hfg.1, hfg.2]
    have hval : ThreeHeightSixGateCertificates.value caller (u + m * z) =
        (cx + cs * u) + (cs * m) * z := by
      unfold ThreeHeightSixGateCertificates.value
      rw [hc.1, hc.2]
      ring
    rw [hval, mod_of_slope h4 z]
    exact h3
  have heval : eval f z =
      ThreeHeightSixGateCertificates.value g.form (u + m * z) := by
    unfold eval ThreeHeightSixGateCertificates.value
    rw [h1, h2, hg.1, hg.2]
    ring
  exact Or.inl (Or.inl ⟨caller, gs, paired, g, mem, u + m * z, hfoot, heval⟩)

/-- Floor127 receipt: helper is `parent (127 + 288*t)` with
    `parent (226 + 512*t)` Foot, at `t = u + m*z`. -/
theorem floor127_floor
    {fgs : List ThreeHeightSixGateCertificates.Gate}
    (book : Row314FootRank.CompanionBook fgs)
    {fg : ThreeHeightSixGateCertificates.Gate} (fmem : fg ∈ fgs)
    {fx fy : Nat}
    (hfg : fg.form.constant = fx ∧ fg.form.slope = fy)
    {f : Form} {z u m : Nat}
    (h1 : f.1 = (82 + 288 * 127) + (288 * 288) * u)
    (h2 : f.2 = (288 * 288) * m)
    (h3 : ((82 + 288 * 226) + (288 * 512) * u) % fy = fx % fy)
    (h4 : ((288 * 512) * m) % fy = 0) :
    Floor LowDonors (eval f z) := by
  have hfoot : Row314FootRank.Foot
      (Row314CommonRank.parent (226 + 512 * (u + m * z))) := by
    refine ⟨fgs, book, fg, fmem, ?_⟩
    show Row314CommonRank.parent (226 + 512 * (u + m * z)) %
        fg.form.slope = fg.form.constant % fg.form.slope
    rw [hfg.1, hfg.2]
    have hval : Row314CommonRank.parent (226 + 512 * (u + m * z)) =
        ((82 + 288 * 226) + (288 * 512) * u) + ((288 * 512) * m) * z := by
      unfold Row314CommonRank.parent
      ring
    rw [hval, mod_of_slope h4 z]
    exact h3
  have heval : eval f z =
      Row314CommonRank.parent (127 + 288 * (u + m * z)) := by
    unfold eval Row314CommonRank.parent
    rw [h1, h2]
    ring
  exact Or.inr (Or.inl ⟨u + m * z, heval, hfoot⟩)

/-- Direct receipt: helper is a direct gate value at `u + m*z`. -/
theorem direct_floor {x y : Nat} {f : Form} {z u m : Nat}
    (h1 : f.1 = x + y * u) (h2 : f.2 = y * m)
    (hd : ∀ t, Row314DirectSupport.Donors (x + y * t)) :
    Floor LowDonors (eval f z) := by
  have heval : eval f z = x + y * (u + m * z) := by
    unfold eval
    rw [h1, h2]
    ring
  rw [heval]
  exact Or.inl (Or.inr (Or.inr (Or.inl (hd (u + m * z)))))

end CollatzConjecture.R329ForestBridge
