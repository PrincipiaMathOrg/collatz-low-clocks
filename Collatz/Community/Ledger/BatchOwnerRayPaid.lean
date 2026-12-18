namespace BatchOwnerRayPaid

/-- Owner-ray helper value from lean-774ca10dff23. -/
def d (t : Nat) : Nat :=
  1820637891733023523897243739794 + 3609833154556168881605846237184 * t

theorem d_mod_576 (t : Nat) : d t % 576 = 82 := by
  unfold d; omega

theorem d_mod_9 (t : Nat) : d t % 9 = 1 := by
  unfold d; omega

theorem d_pos (t : Nat) : 0 < d t := by
  unfold d; omega

/-- Abstract core: contacts + cheaper stock helper + catalogue/Live
    hypotheses (explicit) give Paid; Residual excludes Paid, so the
    owner ray is not Residual and cannot witness Discounted. -/
theorem paid_not_residual
    (Paid Residual Discounted : Nat → Prop)
    (h : Nat)
    (hpaid : Paid h)
    (hres : Residual h → ¬ Paid h) :
    ¬ Residual h :=
  fun hr => hres hr hpaid

theorem owner_not_discounted_witness
    (Paid Residual Discounted : Nat → Prop)
    (h c : Nat)
    (hpaid : Paid h)
    (hres : Residual h → ¬ Paid h)
    (hdisc : Discounted c → Residual h) :
    ¬ Discounted c :=
  fun hd => paid_not_residual Paid Residual Discounted h hpaid hres (hdisc hd)

/-- Stock comparison: helper at fee 2^30 strictly below buyer at fee 2^65
    whenever d < 2^35 * b, in particular under the stated ratio bound. -/
theorem stock_lt {b t : Nat} (hb : 0 < b)
    (hratio : d t < 2 ^ 35 * b) :
    2 ^ 30 * d t < 2 ^ 65 * b := by
  have h1 : 2 ^ 30 * d t < 2 ^ 30 * (2 ^ 35 * b) :=
    Nat.mul_lt_mul_of_pos_left hratio (by decide)
  have h2 : (2:Nat) ^ 30 * (2 ^ 35 * b) = 2 ^ 65 * b := by
    rw [← Nat.mul_assoc]
  omega

#print axioms d_mod_576
#print axioms paid_not_residual
#print axioms owner_not_discounted_witness
#print axioms stock_lt

end BatchOwnerRayPaid
