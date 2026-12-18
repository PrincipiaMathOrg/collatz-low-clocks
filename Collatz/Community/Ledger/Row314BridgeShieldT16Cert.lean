namespace Row314BridgeShieldT16Cert

/-- Helper on the t16 Bridge Shield subcylinder, `u = 1406 + 8192*w`. -/
def helper (w : Nat) : Nat := 53074 + 629856 * (1406 + 8192 * w)

/-- Legacy gate parameter for `b243_217[0]`, form `(3770002, 1990656)`. -/
def gateParam (w : Nat) : Nat := 443 + 2592 * w

/-- CarrySix Edge source value, book form `(2120626, 1119744)`. -/
def source (w : Nat) : Nat := 2120626 + 1119744 * gateParam w

/-- SixDonor ticket parameter for `replace729_92[0]`, form `(4484530, 3981312)`. -/
def ticketParam (w : Nat) : Nat := 124 + 729 * w

theorem helper_eq_gate (w : Nat) :
    helper w = 3770002 + 1990656 * gateParam w := by
  unfold helper gateParam; omega

theorem source_eq_ticket (w : Nat) :
    source w = 4484530 + 3981312 * ticketParam w := by
  unfold source gateParam ticketParam; omega

theorem source_mod4608 (w : Nat) : source w % 4608 = 946 := by
  unfold source gateParam; omega

theorem helper_mod576 (w : Nat) : helper w % 576 = 82 := by
  unfold helper; omega

theorem helper_pos (w : Nat) : 0 < helper w := by
  unfold helper; omega

/-- Abstract Shield assembly: in the ledger, LegacyH1 (gate membership),
CheapSix via the SixDonor ticket, and the CarrySix Edge constructor turn
exactly these three arithmetic identities into `Shield (helper w)`.
Those catalogue definitions are ledger-heavy, so the constructor enters
here as an explicit hypothesis; this file certifies all arithmetic inputs
standalone. -/
theorem shield_of_constructor {Shield : Nat -> Prop}
    (ctor : ∀ w, helper w = 3770002 + 1990656 * gateParam w ->
      source w = 4484530 + 3981312 * ticketParam w ->
      source w % 4608 = 946 -> Shield (helper w))
    (w : Nat) : Shield (helper w) :=
  ctor w (helper_eq_gate w) (source_eq_ticket w) (source_mod4608 w)

#print axioms helper_eq_gate
#print axioms source_eq_ticket
#print axioms shield_of_constructor

end Row314BridgeShieldT16Cert
