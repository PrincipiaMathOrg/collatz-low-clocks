import Collatz.Community.Ledger.OneFamilySparse5747Companion
import Collatz.Community.Ledger.OneFamilySparseMersenneMiddle
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.TriplingBinarySurvivalRays

namespace CollatzConjecture.OneFamilySparse7461UnitUpper
open Function OneFamilySparse5747Companion TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
open private odd_run from Collatz.Community.Ledger.TriplingBinarySurvivalRays
set_option maxHeartbeats 400000
set_option maxRecDepth 6000

private theorem lap (u : ℕ) (hu : 2 ≤ u) : shortcutStep^[3] (8*u-10)=9*u-10 := by
  have h := row 6 8 3 8 9 (u-2) (by decide) (by decide +kernel)
  rw [show 8*u-10=6+8*(u-2) by omega,h]
  omega

private theorem cycle (k u : ℕ) (hu : 2 ≤ u) : shortcutStep^[3*k] (8^k*u-10)=9^k*u-10 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have pos : 0<8^k := by positivity
    have ge : 2 ≤ 8^k*u := le_trans hu (Nat.le_mul_of_pos_left _ pos)
    rw [show 3*(k+1)=3*k+3 by omega,Function.iterate_add_apply,
      show 8^(k+1)*u=8*(8^k*u) by rw [pow_succ];ring,lap _ ge,
      show 9*(8^k*u)=8^k*(9*u) by ring, ih (9*u) (by omega), pow_succ]
    ring_nf

private theorem last_upper (u : ℕ) (hu : 0<u) : shortcutStep^[4] (432*u-10)=243*u-5 := by
  have h := row 422 432 4 238 243 (u-1) (by decide) (by decide +kernel)
  rw [show 432*u-10=422+432*(u-1) by omega,h]
  omega
private theorem last_donor (u : ℕ) (hu : 0<u) : shortcutStep^[2] (108*u-10)=81*u-7 := by
  have h := row 98 108 2 74 81 (u-1) (by decide) (by decide +kernel)
  rw [show 108*u-10=98+108*(u-1) by omega,h]
  omega

private theorem loB (z h M : ℕ) (cofactor : mark (3994+4096*z)=2^(3*h+12)*M) : shortcutStep^[30] (9*buyer (3994+4096*z)-1)=8^h*(432*M)-10 := by
  let w := 3994+4096*z
  let raw := 8^h*M
  have phase : mark w=4096*raw := by
    rw [show mark w=2^(3*h+12)*M from cofactor,pow_add,pow_mul]; dsimp [raw];ring
  change shortcutStep^[30] (9*buyer w-1)=_
  rw [show 9*buyer w-1=721280849379705017+739537035580145664*z by dsimp [buyer,w];omega, row 721280849379705017 739537035580145664 30 3212936169353126 3294258113514384 z (by decide +kernel) (by decide +kernel)]
  rw [show 8^h*(432*M)=432*raw by dsimp [raw];ring]
  dsimp [mark,w] at phase; omega

private theorem hiD (z h M : ℕ) (cofactor : mark (3994+4096*z)=2^(3*h+12)*M) : shortcutStep^[29] (9*donor (3994+4096*z)-1)=8^h*(108*M)-10 := by
  let w := 3994+4096*z
  let raw := 8^h*M
  have phase : mark w=4096*raw := by
    rw [show mark w=2^(3*h+12)*M from cofactor,pow_add,pow_mul]; dsimp [raw];ring
  change shortcutStep^[29] (9*donor w-1)=_
  rw [show 9*donor w-1=3339263191572665+3423782572130304*z by dsimp [donor,w];omega, row 3339263191572665 3423782572130304 29 803234042338274 823564528378596 z (by decide +kernel) (by decide +kernel)]
  rw [show 8^h*(108*M)=108*raw by dsimp [raw];ring]
  dsimp [mark,w] at phase;omega

private theorem loD (z : ℕ) : shortcutStep^[31] (donor (3994+4096*z))=275457490514+282429536481*z := by
  let w :=3994+4096*z
  change shortcutStep^[31] (donor w)=_
  rw [show donor w=371029243508074+380420285792256*z by dsimp [donor,w];omega]
  exact row 371029243508074 380420285792256 31 275457490514 282429536481 z (by decide +kernel) (by decide +kernel)

private theorem two_of_scale (c m : ℕ) (hc : 2≤c) (hm : 0 < m) : 2≤c*m := hc.trans (Nat.le_mul_of_pos_right _ hm)
private theorem floor (n : ℕ) : n ≤ V n := by unfold V rank;split <;>omega
private theorem fee (z : ℕ) : 196609*(275457490514+282429536481*z)≤buyer (3994+4096*z) := by unfold buyer;omega
private theorem useful (h M : ℕ) (pos : 0<M) : 1<2^(2*h+5)*M := by
  have p : 2^1≤2^(2*h+5) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le (by decide : 1<2^1) (p.trans (Nat.le_mul_of_pos_right _ pos))
private theorem affordable_unit (z h M : ℕ) (large : 128≤3*h+12)
    (given : mark (3994+4096*z)=2^(3*h+12)*M) :
    196609*(2^(2*h+5)*M-1)≤buyer (3994+4096*z) := by
  have p : 2^(17+(2*h+5))≤2^(3*h+12) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at p
  have bound := Nat.mul_le_mul_right M p
  rw [Nat.mul_assoc,←given] at bound
  unfold mark at bound;unfold buyer;omega
private theorem charges (u s : ℕ) (q : 243*u=24*s+21) :
    81*u-7=8*s ∧ 243*u-1=24*s+20 ∧ 243*u-5=24*s+16 := by omega
/-- The actual upper at q7461 on the whole unit progression, with all prices at the literal buyer.
The raw cofactor is 3994+4096z. The unit condition uses its true positive upper exponent. -/
theorem original_upper (z h M s : ℕ) (large : 128 ≤ 3*h+12) (pos : 0 < M) (cap : M ≤ 14348907)
    (cofactor : mark (3994+4096*z)=2^(3*h+12)*M) (class_eq : 243*(9^h*M)=24*s+21)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (3994+4096*z))) :
    P (9*buyer (3994+4096*z)-1) ↔ P 1 := by
  let w := 3994+4096*z
  let u := 9^h*M
  have upos : 0<u := by dsimp [u];positivity
  have lob := loB z h M cofactor
  have hid := hiD z h M cofactor
  have lod := loD z
  have qd := earlier w (3*h+12) M large pos cap cofactor below
  change P (donor w) ↔ P (9*donor w-1) at qd
  have fl := floor (buyer w)
  have wpay : P (275457490514+282429536481*z) ↔ P 1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (by positivity) ((fee z).trans fl)
  have pD : P (9*donor w-1) ↔ P 1 := qd.symm.trans
    ((label_iterate inv 31 _).trans ((Iff.of_eq (congrArg P lod)).trans wpay))
  have mD := (cycle h (108*M) (two_of_scale _ _ (by decide) pos)).trans
    (show 9^h*(108*M)-10=108*u-10 by unfold u;rw [Nat.mul_left_comm (9^h)])
  have mB := (cycle h (432*M) (two_of_scale _ _ (by decide) pos)).trans
    (show 9^h*(432*M)-10=432*u-10 by unfold u;rw [Nat.mul_left_comm (9^h)])
  have preD := (label_iterate inv 29 _).trans (Iff.of_eq (congrArg P hid))
  have preB := (label_iterate inv 30 _).trans (Iff.of_eq (congrArg P lob))
  have dlo : P (9*donor w-1) ↔ P (81*u-7) := preD.trans
    (((label_iterate inv (3*h) _).trans (Iff.of_eq (congrArg P mD))).trans
      ((label_iterate inv 2 _).trans (Iff.of_eq (congrArg P (last_donor u upos)))))
  have blo : P (9*buyer w-1) ↔ P (243*u-5) := preB.trans
    (((label_iterate inv (3*h) _).trans (Iff.of_eq (congrArg P mB))).trans
      ((label_iterate inv 4 _).trans (Iff.of_eq (congrArg P (last_upper u upos)))))
  let e:=2*h+5
  have many := useful h M pos
  have affordable := affordable_unit z h M large cofactor
  have p0 : P (2^e*M-1) ↔ P 1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (Nat.sub_pos_of_lt many) (affordable.trans fl)
  have exp : 3^e*M=243*u := by dsimp [e,u];rw [pow_add,pow_mul];norm_num;ring
  have pt := (label_iterate inv e (2^e*M-1)).trans (Iff.of_eq (congrArg P (odd_run e M pos)))
  rw [exp] at pt
  change 243*u=24*s+21 at class_eq
  obtain ⟨h1,h2,h3⟩ := charges u s class_eq
  have one : P (8*s) ↔ P 1 := by simpa only [h1] using dlo.symm.trans pD
  have two : P (24*s+20) ↔ P 1 := by simpa only [h2] using pt.symm.trans p0
  rw [h3] at blo
  exact blo.trans (OneFamilySparseMersenneMiddle.upper_of_outer s inv one two)

#print axioms original_upper
end CollatzConjecture.OneFamilySparse7461UnitUpper
