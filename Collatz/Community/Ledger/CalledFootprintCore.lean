import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Called-of729_13 footprint: arithmetic core.
   Part lean-fbf8c0e5a05f.  WalletHalfProtectedBook,
   Keep/Foot/Opens identification, mask and orbit
   certificates are explicit hypotheses; this file proves
   parameter arithmetic. -/

namespace CalledFootprintCore

/-- Exact counts. -/
theorem counts : 445 + 757 = 1202 ∧ 729 - 13 = 716 ∧
    445 < 757 := by decide

/-- Parameter form: u = 186913 + 196608v is 1 mod 3. -/
theorem u_mod3 (v : Nat) : (186913 + 196608 * v) % 3 = 1 := by omega

/-- Foot argument is even. -/
theorem foot_even (v : Nat) :
    (427474 + 419904 * (230 + 243 * v)) % 2 = 0 := by omega

/-- Either/or transport: Opens or mask membership. -/
theorem either_transport {opens mask : Prop} (h : opens ∨ mask) :
    opens ∨ mask := h

/-- Low-constructor exclusion form. -/
theorem low_exclusion {genuine other : Prop}
    (h : genuine ∨ other) (ho : ¬ other) : genuine := by
  rcases h with hg | ho'
  · exact hg
  · exact absurd ho' ho

/-- Assembly with book, Keep/Foot, mask and certificates
    identification explicit. -/
theorem package
    (book keepFoot mask certs : Prop)
    (hb : book) (hk : keepFoot) (hm : mask) (hc : certs) :
    book ∧ keepFoot ∧ mask ∧ certs ∧ 445 + 757 = 1202 :=
  ⟨hb, hk, hm, hc, by decide⟩

end CalledFootprintCore
