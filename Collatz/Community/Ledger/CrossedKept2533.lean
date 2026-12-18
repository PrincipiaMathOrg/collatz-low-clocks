import Collatz.Community.Ledger.KeptEdge
import Collatz.Community.Ledger.Row314MiddleCrossed2533

/-! Exact Middle Kept classification of crossed companion-five callers 25 and 33.

Exclude the floor and all non-legacy donors on both whole rays. A legacy
donor off the floor forces an image of a companion footprint. Conversely,
a footprint image both gives Keep and prevents promotion. Solve the only
possible image congruence and exhibit the gate on its entire progression.
The final theorem uses the existing Middle weight at the actual caller. -/

namespace CollatzConjecture.KeptFloor
open Original54Crossed (B)
open Row314StratifiedPrice (Floor)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)

set_option maxHeartbeats 0
set_option maxRecDepth 30000

/-- Two original callers and the possible source of their 4775 image. -/
private inductive Ray : ℕ → Prop where
  | first (q : ℕ) : Ray (143436361358386 + 1266637395197952*q)
  | second (q : ℕ) : Ray (152817770515762 + 316659348799488*q)
  | image (k : ℕ) : Ray (33750866697976882 + 40532396646334464*k)

private def test (f : Form) := decide (
  separated 143436361358386 1266637395197952 f.constant f.slope ∧
  separated 152817770515762 316659348799488 f.constant f.slope ∧
  separated 33750866697976882 40532396646334464 f.constant f.slope)

private theorem miss {f : Form} (ok : test f = true) {b : ℕ} (mem : Ray b) :
    b % f.slope ≠ f.constant % f.slope := by
  obtain ⟨x,y,z⟩ := of_decide_eq_true ok
  cases mem with
  | first q => exact excludes x q
  | second q => exact excludes y q
  | image k => exact excludes z k

private theorem cheapTest {gs} (known : Row314JointCheap.Known gs) :
    gs.all (fun g => test g.form) = true := by
  cases known <;> decide +kernel

private theorem interiorTest {rs} (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => test r.gate.form) = true := by
  cases path <;> decide +kernel

private theorem offLow {b : ℕ} (mem : Ray b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact miss (List.all_eq_true.mp (cheapTest known) g hg) mem hit
  · exact miss (List.all_eq_true.mp (interiorTest path) r hr) mem hit

theorem floor25 (q : ℕ) : ¬ Floor LowDonors (B 25 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · exact offLow (.first q) low
  · change 143436361358386 + 1266637395197952*q = 82+288*(127+288*t) at eq
    omega
  · change 143436361358386 + 1266637395197952*q = 82+288*(1007+1728*t) at eq
    omega

private theorem image_off_low (q t : ℕ) (eq : B 33 q = Row314StratifiedPrice.parent (1007+1728*t)) :
    ¬ LowDonors (Row314StratifiedPrice.parent (4775+8192*t)) := by
  change 152817770515762 + 316659348799488*q = 82+288*(1007+1728*t) at eq
  have image : 82+288*(4775+8192*t) = 33750866697976882 + 40532396646334464*(q/27) := by
    omega
  change ¬ LowDonors (82+288*(4775+8192*t))
  rw [image]
  exact offLow (.image (q/27))

theorem floor33 (q : ℕ) : ¬ Floor LowDonors (B 33 q) := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact offLow (.second q) low
  · change 152817770515762 + 316659348799488*q = 82+288*(127+288*t) at eq
    omega
  · exact image_off_low q t eq low

end CollatzConjecture.KeptFloor

namespace CollatzConjecture.KeptFoot
open Original54Crossed (B)
open Row314FootRank (Foot CompanionBook)
open ThreeHeightSixGateCertificates (Form)
open RebookedCrossedCuts (separated excludes)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Cancel the slope after checking one representative and the reduced modulus. -/
private theorem residue {a b q m c d r : ℕ} (hit : (a+b*q)%m=c%m)
    (test : 0 < m ∧ (a+b*r)%m=c%m ∧ m / m.gcd b = d ∧ r < d) :
    q%d = r := by
  obtain ⟨pos,repr,period,lt⟩ := test
  have eq : a+b*q ≡ a+b*r [MOD m] := hit.trans repr.symm
  have red := (Nat.ModEq.add_left_cancel' a eq).cancel_left_div_gcd pos
  rw [period] at red
  exact (show q%d=r%d from red).trans (Nat.mod_eq_of_lt lt)

private def checkGate (g : Form) := decide (
  separated 33750866697976882 40532396646334464 g.constant g.slope ∨
    (g.constant=45981473842 ∧ g.slope=29386561536))

private theorem table {gs} (h : CompanionBook gs) :
    gs.all (fun g => checkGate g.form) = true := by
  cases h <;> decide +kernel

theorem image25 (q : ℕ) : ¬Row314StratifiedPrice.Image Foot (B 25 q) := by
  rintro ⟨t,eq,_⟩
  change 143436361358386+1266637395197952*q = 82+288*(1007+1728*t) at eq
  have sep : separated 143436361358386 1266637395197952 290098 497664 := by decide +kernel
  apply excludes sep q
  rw [eq,show 82+288*(1007+1728*t)=290098+497664*t by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem image33 (q : ℕ) (off : q%43046721 ≠ 39147970) :
    ¬Row314StratifiedPrice.Image Foot (B 33 q) := by
  rintro ⟨t,eq,h⟩
  apply off
  change 152817770515762+316659348799488*q = 82+288*(1007+1728*t) at eq
  change Foot (82+288*(4775+8192*t)) at h
  have congr : (152817770515762+316659348799488*q)%497664 = 290098%497664 := by
    rw [eq,show 82+288*(1007+1728*t)=290098+497664*t by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have qr : q%27=22 := residue congr (by decide +kernel)
  let u := q/27
  have qeq : q=22+27*u := by dsimp [u]; omega
  have teq : 82+288*(4775+8192*t)=33750866697976882+40532396646334464*u := by
    rw [qeq] at eq
    omega
  rw [teq] at h
  obtain ⟨gs,book,g,mem,hit⟩ := h
  have facts := of_decide_eq_true (List.all_eq_true.mp (table book) g mem)
  rcases facts with sep | ⟨hc,hs⟩
  · exact False.elim (excludes sep u hit)
  · rw [hc,hs] at hit
    have ur : u%1594323=1449924 := residue hit (by decide +kernel)
    have rep : q=39147970+43046721*(u/1594323) := by omega
    rw [rep,Nat.add_mul_mod_self_left]

theorem image33_hit (q : ℕ) (hit : q%43046721 = 39147970) :
    Row314StratifiedPrice.Image Foot (B 33 q) := by
  let v := q/43046721
  have shape : q=39147970+43046721*v := by dsimp [v]; omega
  refine ⟨24909518952224116+27390260577042432*v,?_,?_⟩
  · change 152817770515762+316659348799488*q =
      82+288*(1007+1728*(24909518952224116+27390260577042432*v))
    rw [shape]
    ring
  · refine ⟨_,CompanionBook.of19683_11115,⟨⟨45981473842,29386561536⟩,11,true⟩,?_,?_⟩
    · simp [Row314FootRank.b19683_11115]
    · change (82+288*(4775+8192*(24909518952224116+27390260577042432*v)))%29386561536 =
        45981473842%29386561536
      rw [show 82+288*(4775+8192*(24909518952224116+27390260577042432*v)) =
              45981473842+29386561536*(1999857259716+2199023255552*v) by ring]
      exact Nat.add_mul_mod_self_left _ _ _

end CollatzConjecture.KeptFoot

namespace CollatzConjecture.CrossedKept2533

open Original54Crossed (B)
open Row314MiddleFootprints (Kept Allowed SixDonor)
open Row314StratifiedPrice (Floor Image)
open Row314LocalizedFootprints (LowDonors)
open Row314FootRank (Foot)
open ThreeHeightSixGateCertificates (Form value)
open RebookedCrossedCuts (separated excludes)
open Row314TwoFamilyIndependentFootprints (protected_five_iff)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private inductive Caller : ℕ → Prop where
  | first (q : ℕ) : Caller (143436361358386 + 1266637395197952*q)
  | second (q : ℕ) : Caller (152817770515762 + 316659348799488*q)

private def misses (f : Form) := decide (
  separated 143436361358386 1266637395197952 f.constant f.slope ∧
  separated 152817770515762 316659348799488 f.constant f.slope)

private theorem test {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => misses r.gate.form) = true := by
  cases reg <;> decide +kernel

private theorem avoids {a h q c s t : ℕ} (eq : a+h*q = c+s*t)
    (ok : separated a h c s) : False := by
  apply excludes ok q
  rw [eq, Nat.add_mul_mod_self_left]

private theorem noFive {b : ℕ} (mem : Caller b) : ¬Row314MiddleOwnOne.FiveDonor b := by
  rintro ⟨_,rs,used,r,hr,t,eq⟩
  obtain ⟨a,c⟩ := of_decide_eq_true (List.all_eq_true.mp (test used) r hr)
  unfold value at eq
  cases mem with
  | first _ => exact avoids eq a
  | second _ => exact avoids eq c

private theorem noDirect {b : ℕ} (mem : Caller b) : ¬Row314RaisedFiveLower.MiddleImages b := by
  intro image
  cases mem with
  | first q =>
    generalize eq : 143436361358386 + 1266637395197952*q = y at image
    cases image <;> exact avoids eq (by decide +kernel)
  | second q =>
    generalize eq : 152817770515762 + 316659348799488*q = y at image
    cases image <;> exact avoids eq (by decide +kernel)

/-- At the 4775 source, neither of the two extra Keep clauses is arithmetically
possible. Its base membership gives either a floor image or a footprint image. -/
private theorem legacy_image {b : ℕ} (nf : ¬Floor LowDonors b)
    (leg : Row314MiddleLegacy.Legacy b) : Image Foot b := by
  obtain ⟨t,eq,src⟩ := leg
  rcases src with (foot | low | impossible) | ⟨u,bad,_⟩ | ⟨u,bad,_⟩
  · exact ⟨t,eq,foot⟩
  · exact False.elim (nf (.inr (.inr ⟨t,eq,low⟩)))
  · exact impossible.elim
  · change 82+288*(4775+8192*t) = 82+288*(127+288*u) at bad
    omega
  · change 82+288*(4775+8192*t) = 82+288*(1007+1728*u) at bad
    omega

private theorem kept_image {v : Fin 36} {q : ℕ} (mem : Caller (B v q))
    (five : B v q % 2304 = 2098) (nf : ¬Floor LowDonors (B v q))
    (ns : ¬SixDonor (B v q)) (kept : Kept (B v q)) :
    Image Foot (B v q) := by
  have mid := ((protected_five_iff _).mp kept.1).resolve_left nf
  by_contra absent
  apply kept.2
  refine ⟨five,Row314MiddleCrossed2533.not_raised v q five,mid,nf,?_⟩
  rintro (a | a | a | a)
  · exact ns a
  · exact noFive mem a
  · exact noDirect mem a
  · exact absent (legacy_image nf a)

private theorem image_kept {b : ℕ} (image : Image Foot b) : Kept b := by
  refine ⟨(protected_five_iff b).mpr (.inr (.inr image)),?_⟩
  rintro ⟨_,_,_,_,allowed⟩
  obtain ⟨t,eq,foot⟩ := image
  exact allowed (.inr (.inr (.inr ⟨t,eq,Row314JointPrice.keep_of_foot foot⟩)))

private theorem isFive {v : Fin 36} (hv : 13 ≤ v.val) (q : ℕ) :
    B v q % 2304 = 2098 := by
  rcases (Original54Crossed.rows v q).1 with ⟨_,lt⟩ | ⟨res,_⟩
  · omega
  · exact res

theorem not_kept25 (q : ℕ) : ¬Kept (B 25 q) :=
  fun kept => KeptFoot.image25 q (kept_image (.first q) (isFive (v:=25) (by decide) q)
    (KeptFloor.floor25 q) (KeptEdge.noSix25 q) kept)

theorem not_kept33 (q : ℕ) (off : q%43046721 ≠ 39147970) : ¬Kept (B 33 q) :=
  fun kept => KeptFoot.image33 q off (kept_image (.second q) (isFive (v:=33) (by decide) q)
    (KeptFloor.floor33 q) (KeptEdge.noSix33 q) kept)

theorem kept33_iff (q : ℕ) : Kept (B 33 q) ↔ q%43046721 = 39147970 := by
  constructor
  · intro kept
    by_contra off
    exact not_kept33 q off kept
  · exact fun hit => image_kept (KeptFoot.image33_hit q hit)

/-- Apply the existing high-price purchase at the very same Middle weight. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (which : v=25 ∨ (v=33 ∧ q%43046721 ≠ 39147970))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (B v q)) :
    Q P (B v q) := by
  have five : B v q % 2304 = 2098 ∧ ¬Kept (B v q) := by
    rcases which with rfl | ⟨rfl,off⟩
    · exact ⟨isFive (by decide) q,not_kept25 q⟩
    · exact ⟨isFive (by decide) q,not_kept33 q off⟩
  generalize B v q = b at five below ⊢
  obtain ⟨res,free⟩ := five
  have live : Live b := by
    have e : b = 2098+2304*(b/2304) := by omega
    rw [e]
    exact Original54CrossedRank.h2live _
  obtain ⟨h, rfl, cls⟩ : ∃ h : ℕ, b = 82+288*h ∧ h%8=7 :=
    ⟨b/288,by omega,by omega⟩
  exact Row314MiddleRaise.comp_five (E:=Allowed) (L:=L) (h:=h) inv cls free live below

end CollatzConjecture.CrossedKept2533
