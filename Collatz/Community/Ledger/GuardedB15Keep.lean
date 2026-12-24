import Collatz.Community.Ledger.GuardedB15Owners
import Collatz.Community.Ledger.Row314LocalizedFootprints

/-!
# Guarded B15: owners are not `Keep` off the classes 10, 16, 23, 26, 28 mod 32

For each of the 21 owner families of `GuardedB15Owners` the owner value
`value (header i).form u` runs along `F + D k` while the tile index runs along `t = r + h k`.
`Keep` (= `Row314StratifiedPrice.Keep LowDonors Donors`) is covered by congruence classes:
the companion-six `Foot` books, the joint cheap `ExtraCheap` books (which contain `Called`,
`DirectSupport.Donors` and `VirtualLocalRays.Donors`), the joint interior `PathData` books and
two image rays.  For every such class and every owner family a Boolean gcd test, split by
`k mod 32`, shows that the class is met only when `t % 32 ∈ {10,16,23,26,28}`.
-/

namespace CollatzConjecture.GuardedB15Keep
open ThreeHeightSixGateCertificates (Form Gate value)
open GuardedB15Owners (Fam fams In)

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def isBad (s : ℕ) : Bool := s == 10 || s == 16 || s == 23 || s == 26 || s == 28

/-- `true` when `F + D k` is never `≡ x (mod w)`. -/
def off (F D x w : ℕ) : Bool := F % Nat.gcd D w != x % Nat.gcd D w

theorem of_off {F D x w : ℕ} (h : off F D x w = true) (k : ℕ) : (F + D*k) % w ≠ x % w := by
  intro e
  have bad : F % Nat.gcd D w ≠ x % Nat.gcd D w := by simpa [off] using h
  have m1 : D % Nat.gcd D w = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have g := Nat.gcd_dvd_right D w
  have same := congrArg (· % Nat.gcd D w) e
  simp only [Nat.mod_mod_of_dvd _ g] at same
  apply bad
  simpa [Nat.add_mod, Nat.mul_mod, m1] using same

/-- An owner family `(F, D, r, h)` avoids the class `x mod w` whenever `t % 32` is good. -/
def famSafe (F D r h x w : ℕ) : Bool :=
  off F D x w || (List.range 32).all (fun j => isBad ((r + h*j) % 32) || off (F + D*j) (32*D) x w)

theorem of_famSafe {F D r h x w : ℕ} (ok : famSafe F D r h x w = true) (k : ℕ)
    (good : isBad ((r + h*k) % 32) = false) : (F + D*k) % w ≠ x % w := by
  unfold famSafe at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with ok | ok
  · exact of_off ok k
  have hj := List.all_eq_true.mp ok (k % 32) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have tmod : (r + h*(k%32)) % 32 = (r + h*k) % 32 :=
    ((Nat.mod_modEq k 32).mul_left h).add_left r
  rw [tmod, good, Bool.false_or] at hj
  have e := of_off hj (k/32)
  have split : F + D*(k%32) + 32*D*(k/32) = F + D*k := by
    conv_rhs => rw [← Nat.mod_add_div k 32]
    ring
  rwa [split] at e

/-- The owner progressions `(F, D, r, h)` of the 21 families, in the order of `fams`. -/
def owners : List (ℕ × ℕ × ℕ × ℕ) :=
  [(70532146,143327232,29058,59049),
   (12798514,13436928,23408,24576),
   (6743234098,9172942848,10548200,14348907),
   (7339880242,13759414272,31499,59049),
   (2680867378,3439853568,5113,6561),
   (5520178,26873856,10096,49152),
   (266720796082,1320903770112,11923,59049),
   (815410,4478976,1258,6912),
   (12238642,26873856,22384,49152),
   (77103654706,660451885056,45228935,387420489),
   (241355314,1146617856,460,2187),
   (76204594,382205952,145,729),
   (46904665906,73383542784,27514235,43046721),
   (2269216306,10319560704,1051749,4782969),
   (141997618,161243136,45387987824,51539607552),
   (3884338,26873856,2715349680106,18786186952704),
   (4958002,8957952,433236758506,782757789696),
   (3921202,8957952,50761473514,115964116992),
   (22862386,26873856,31963933567978,37572373905408),
   (56883250,80621568,606754672,859963392),
   (131919922,725594112,74612905750581226,410390516044136448)]

/-- Each family's header claim gives its owner progression. -/
def hdrOK : Bool := fams.all fun f =>
  match Row314CompFiveData.header f.node with
  | none => false
  | some cl => owners.any fun o =>
      o == (cl.form.constant + cl.form.slope*f.u0, cl.form.slope*f.du, f.r, f.h)

theorem hdr_ok : hdrOK = true := by decide +kernel

theorem owner_of {i u t : ℕ} {cl : Row314EnvelopePaths.Claim} (hin : In i u t)
    (hc : Row314CompFiveData.header i = some cl) :
    ∃ o ∈ owners, ∃ k, value cl.form u = o.1 + o.2.1*k ∧ t = o.2.2.1 + o.2.2.2*k := by
  obtain ⟨f, fmem, node, k, hu, ht⟩ := hin
  have ok := List.all_eq_true.mp hdr_ok f fmem
  rw [node, hc] at ok
  simp only [List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨o, omem, oe⟩ := ok
  refine ⟨o, omem, k, ?_, ?_⟩
  · rw [oe, hu]; simp only [value]; ring
  · rw [oe, ht]

/-- The class `x mod w` is safe for every owner family. -/
def safe (x w : ℕ) : Bool := owners.all fun o => famSafe o.1 o.2.1 o.2.2.1 o.2.2.2 x w

theorem avoid_of_safe {x w i u t : ℕ} {cl : Row314EnvelopePaths.Claim} (ok : safe x w = true)
    (hin : In i u t) (hc : Row314CompFiveData.header i = some cl)
    (good : isBad (t % 32) = false) : value cl.form u % w ≠ x % w := by
  obtain ⟨o, omem, k, hv, ht⟩ := owner_of hin hc
  rw [hv]
  subst ht
  exact of_famSafe (List.all_eq_true.mp ok o omem) k good

/-- The congruence hull of `Keep`. -/
def Cong (b : ℕ) : Prop :=
  Row314FootRank.Foot b ∨ Row314JointCheap.ExtraCheap b ∨ Row314JointInterior.Donors b ∨
    b % 82944 = 36658 % 82944 ∨ b % 497664 = 290098 % 497664

theorem cong_of_keep {b : ℕ}
    (k : Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors (fun _ => False) b) :
    Cong b := by
  rcases k with base | ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩
  · rcases base with foot | extra
    · exact Or.inl foot
    · rcases extra with low | f
      · rcases low with c | j | d | v
        · exact Or.inr (Or.inl (Row314FootCallerCheap.called_in_original c))
        · exact Or.inr (Or.inr (Or.inl j))
        · exact Or.inr (Or.inl (Row314DirectSupport.subset_cheap d))
        · exact Or.inr (Or.inl (Row314VirtualLocalRays.donors_are_extraCheap v))
      · exact f.elim
  · right; right; right; left
    show (82 + 288*(127 + 288*t)) % 82944 = 36658 % 82944
    omega
  · right; right; right; right
    show (82 + 288*(1007 + 1728*t)) % 497664 = 290098 % 497664
    omega

theorem foot_safe : ∀ gs, Row314FootRank.CompanionBook gs →
    (gs.all fun g => safe g.form.constant g.form.slope) = true := by
  intro gs h; cases h <;> decide +kernel

theorem cheap_safe : ∀ gs, Row314JointCheap.Known gs →
    (gs.all fun g => safe g.form.constant g.form.slope) = true := by
  intro gs h; cases h <;> decide +kernel

theorem interior_safe : ∀ rs, Row314JointInterior.PathData rs →
    (rs.all fun r => safe r.gate.form.constant r.gate.form.slope) = true := by
  intro rs h; cases h <;> decide +kernel

theorem image_safe : safe 36658 82944 = true ∧ safe 290098 497664 = true := by decide +kernel

/-- **Mark half, Guarded B15.** An owner on a listed family, whose tile index avoids
`10, 16, 23, 26, 28 (mod 32)`, is not `Keep`. -/
theorem not_keep {i u t : ℕ} {cl : Row314EnvelopePaths.Claim} (hin : In i u t)
    (hc : Row314CompFiveData.header i = some cl)
    (h10 : t % 32 ≠ 10) (h16 : t % 32 ≠ 16) (h23 : t % 32 ≠ 23) (h26 : t % 32 ≠ 26)
    (h28 : t % 32 ≠ 28) :
    ¬ Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors (fun _ => False)
      (value cl.form u) := by
  have good : isBad (t % 32) = false := by
    simp only [isBad, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega
  intro k
  rcases cong_of_keep k with ⟨gs, book, g, mem, e⟩ | ⟨gs, book, g, mem, e⟩ |
      ⟨rs, book, r, mem, e⟩ | e | e
  · exact avoid_of_safe (List.all_eq_true.mp (foot_safe gs book) g mem) hin hc good e
  · exact avoid_of_safe (List.all_eq_true.mp (cheap_safe gs book) g mem) hin hc good e
  · exact avoid_of_safe (List.all_eq_true.mp (interior_safe rs book) r mem) hin hc good e
  · exact avoid_of_safe image_safe.1 hin hc good e
  · exact avoid_of_safe image_safe.2 hin hc good e

#print axioms not_keep
end CollatzConjecture.GuardedB15Keep
