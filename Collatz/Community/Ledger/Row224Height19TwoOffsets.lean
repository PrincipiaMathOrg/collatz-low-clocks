import Collatz.Community.Ledger.Row224PaidCofactorClasses

/-! The entire original height-19 cofactor class `37437877 mod (9*2^23)`.
The earlier interval table supplies nineteen children. Two direct helper
walks join the arms on the two missing residues of the common grid. -/
namespace CollatzConjecture.Row224Height19TwoOffsets

open TriplingNineStackedThree ThreeRow314Height41 Row224IndependentIntervalWalks
  Row224PaidCofactorClasses

private def stride : ℕ := 2^47*3^5

private def parentBase (r : ℕ) : ℕ := 20+2^21*r

private def paidByMeeting (r : ℕ) (gates : List (ℕ × ℕ × ℕ)) : Bool :=
  let b := parentBase r
  gates.all (okH b stride) &&
    decide (walk (arm b 47 5) gates = some (arm (9*b-1) 47 7))

private def gates141 : List (ℕ × ℕ × ℕ) :=
  [(88705652456395,20,17), (4978443779775595,48,3),
   (106566977374219,6,26), (5046366006408178,29,15)]

private def gates189 : List (ℕ × ℕ × ℕ) :=
  [(100235383427188,15,20), (16019572841418187,35,12),
   (5625529008783355,43,6), (142717958043787,6,26), (6758257292473330,29,15)]

private theorem checked141 : paidByMeeting 10682581429 gates141 = true := by decide +kernel

private theorem checked189 : paidByMeeting 14306460085 gates189 = true := by decide +kernel

private theorem meeting_sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (r : ℕ) (gates : List (ℕ × ℕ × ℕ)) (checked : paidByMeeting r gates = true)
    (k n : ℕ) (height : 56+72*k = 2^19*n) (residue : n % 16307453952 = r)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  let m := n / 16307453952
  let b := parentBase r
  have chart : n = r + 16307453952*m := by
    have h := Nat.mod_add_div n 16307453952
    rwa [residue, eq_comm] at h
  have shape : 244+288*k = b + stride*m := calc
    244+288*k = 20+4*(56+72*k) := by ring
    _ = 20+2^21*n := by rw [height]; ring
    _ = b + stride*m := by rw [chart]; dsimp [b, parentBase, stride]; ring
  have bottom : Bottom (b+stride*m) := by
    rw [← shape]
    exact Or.inl (by omega)
  have upper : 9*(b+stride*m)-1 = (9*b-1)+2^47*3^7*m := by
    have slope : 9*(stride*m) = 2^47*3^7*m := by unfold stride; ring
    have positive : 0 < b := by unfold b parentBase; positivity
    rw [Nat.mul_add, slope]
    omega
  simp only [paidByMeeting, Bool.and_eq_true, decide_eq_true_eq] at checked
  rw [shape] at below ⊢
  rw [upper]
  exact (arm_iff hp b 47 5 m).trans
    ((walk_sound hp b stride m bottom below gates _ _ checked.1 checked.2).trans
      (arm_iff hp (9*b-1) 47 7 m).symm)

private def older : Whole :=
  decodeWhole 19 23
    (37437877,216,[36280,19956,74377,128795,166895,330154,275732,438993,8202,
      1967323,1477544,1096603,3055722,606824,57183,338354,501615,120674,283935])

private theorem older_checked : older.children.all (Entry.check 19) = true := by decide +kernel

private def covers (q : ℕ) : Bool :=
  (q == 141 || q == 189) ||
    older.children.any (fun entry =>
      decide (entry.period ∣ 16307453952) &&
        decide ((37437877+75497472*q) % entry.period = entry.residue))

private theorem coverage : (List.range 216).all covers = true := by decide +kernel

private theorem grid_residue (q : ℕ) :
    (37437877+75497472*q) % 16307453952 = 37437877+75497472*(q%216) := by
  have eq := congrArg (fun m => 37437877+75497472*m) (Nat.mod_add_div q 216).symm
  have form : 37437877+75497472*q =
      (37437877+75497472*(q%216))+16307453952*(q/216) :=
    eq.trans (by ring)
  have h := Nat.mod_lt q (by decide : 0 < 216)
  rw [form, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The callback on every member of the original cofactor class,
with no further restriction on `q`. -/
theorem callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k q : ℕ) (height : 56+72*k = 2^19*(37437877+75497472*q))
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  have mem : q%216 ∈ List.range 216 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have covered := List.all_eq_true.mp coverage _ mem
  simp only [covers, Bool.or_eq_true, beq_iff_eq] at covered
  rcases covered with (new141 | new189) | prior
  · refine meeting_sound hp _ gates141 checked141 k _ height ?_ below
    rw [grid_residue q, new141]
  · refine meeting_sound hp _ gates189 checked189 k _ height ?_ below
    rw [grid_residue q, new189]
  · obtain ⟨entry, member, h⟩ := List.any_eq_true.mp prior
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine entry.sound hp 19 (List.all_eq_true.mp older_checked entry member) k _ height ?_ below
    rw [← Nat.mod_mod_of_dvd _ h.1, grid_residue q]
    exact h.2

#print axioms callback

end CollatzConjecture.Row224Height19TwoOffsets
