/-
# Twenty-six literal-M35 mixed phase-one words, replayed in the kernel

Part `lean-22673347a467` of the Principia Collatz project.  The data are the 26 rows
`W 1 N 10 word` of the exact patch published in Findings `n-61f347c1ec`
(@JulianJuan via Codex, 2026-12-09 06:45 UTC).  The patch was decoded from the note's
base64/gzip block; the gzip digest is
`3405fe776969be97253564cf1a303e5d1111566d0ccc7002d18c941f32035f9e`, exactly the digest
printed in the note.  Substituting these 26 rows into the archive partition
`mixed-outlet-cover-1-11.tsv` (SHA-256
`4460be69f05f2f319cf8e3cde90c5e3c736c2fddb9b6240b55243308e09a5e7d`, as printed) and
running the archive's own `mixed_verify.py` passes on all 2,943 rows, with covered
weight `18132/19683` and open weight `1551/19683`; that is the note's `18133/19683`
and `1550/19683` minus exactly the one separately published `50797` row of
`n-02e20fb70d`, which is NOT part of this file.

This file is a *checked reflection* of the archive's word verifier: `accept` below is
that verifier, with every modular inverse replaced by a cleared-denominator congruence
plus an explicit coprimality flag, so that nothing is computed outside `ℤ`/`ℕ`/`ℚ`
arithmetic the kernel can run.  Each of the 26 rows is discharged by `decide +kernel`.

What is proved here, for every one of the 26 rows: the word is accepted at its own
residue class `N` mod `3 ^ 10` in physical phase 1 at tier 10; the binary precision it
uses is at most 141; every gate form `b * r + (z + b)` of the word is positive and
strictly below the original cap `38 * r`; and the terminal form satisfies
`0 < a * r + c < r`, all of this for *every* rational `r ≥ 2 ^ 141 - 1`.

What is NOT proved here, stated plainly: this file does not re-derive the meaning of
the eight letters `D H O I G R L U` as shortcut-orbit and gate moves.  That reading is
the archive's grammar, and it is the step that turns acceptance into the physical
comparison `P (54 * r + 31) ↔ P y` with `0 < y < r`.  The lineage this serves (the
literal-M35 thirteen-callback route) is superseded by the 12-09 one-callback
reduction, so nothing here changes the open-profile count.

The mark list `m35` is the literal 35-pair mask of the archive `n-fce206e1b2`, in the
file's own order; it is byte-identical to the landed `m35` of
`Collatz/Community/Ledger/TwoGateMinusSeventeenDescent.lean` (check
`94f1bd4aea694195a35c865d7403f1f9`, landed).  It is restated here rather than imported,
so this file depends on no Principia module.
-/
import Mathlib.Tactic

set_option maxRecDepth 100000

namespace CollatzConjecture
namespace LiteralM35MixedPhaseOneWords

/-! ## The literal mask -/

/-- The literal M35 mark list: 35 pairs `(M, rho)`. -/
def m35 : List (ℕ × ℕ) :=
  [(4, 1), (8192, 2031), (262144, 194543),
   (1099511627776, 1099511627759), (1099511627776, 1099511627768), (1099511627776, 1099511627775),
   (1099511627776, 0), (72, 55), (128, 0),
   (16, 9), (16, 3), (32, 6),
   (32, 2), (64, 4), (64, 44),
   (128, 88), (128, 72), (256, 144),
   (256, 48), (512, 96), (512, 32),
   (1024, 64), (1024, 704), (1024, 192),
   (4608, 3520), (4608, 2368), (2304, 1504),
   (2304, 928), (1024, 576), (512, 352),
   (512, 288), (256, 16), (256, 176),
   (128, 8), (16, 10)]

theorem m35_length : m35.length = 35 := by rfl

/-- One mark, split into the exponent of its 2-part, its odd part and its residue.
The archive verifier tests the 2-part against the gate base and the odd part against
the gate's selector image. -/
structure Mark where
  e2 : ℕ
  odd : ℕ
  res : ℕ
  deriving DecidableEq

/-- The split form of `m35`, in the same order. -/
def marks : List Mark :=
  [⟨2, 1, 1⟩, ⟨13, 1, 2031⟩, ⟨18, 1, 194543⟩,
   ⟨40, 1, 1099511627759⟩, ⟨40, 1, 1099511627768⟩, ⟨40, 1, 1099511627775⟩,
   ⟨40, 1, 0⟩, ⟨3, 9, 55⟩, ⟨7, 1, 0⟩,
   ⟨4, 1, 9⟩, ⟨4, 1, 3⟩, ⟨5, 1, 6⟩,
   ⟨5, 1, 2⟩, ⟨6, 1, 4⟩, ⟨6, 1, 44⟩,
   ⟨7, 1, 88⟩, ⟨7, 1, 72⟩, ⟨8, 1, 144⟩,
   ⟨8, 1, 48⟩, ⟨9, 1, 96⟩, ⟨9, 1, 32⟩,
   ⟨10, 1, 64⟩, ⟨10, 1, 704⟩, ⟨10, 1, 192⟩,
   ⟨9, 9, 3520⟩, ⟨9, 9, 2368⟩, ⟨8, 9, 1504⟩,
   ⟨8, 9, 928⟩, ⟨10, 1, 576⟩, ⟨9, 1, 352⟩,
   ⟨9, 1, 288⟩, ⟨8, 1, 16⟩, ⟨8, 1, 176⟩,
   ⟨7, 1, 8⟩, ⟨4, 1, 10⟩]

theorem marks_length : marks.length = 35 := by rfl

/-- The split is faithful: recombining each mark gives back `m35` literally. -/
theorem marks_eq_m35 : marks.map (fun m => (2 ^ m.e2 * m.odd, m.res)) = m35 := by decide

/-- Every odd part is `1` or `9`, which is what the archive's reader enforces. -/
theorem marks_odd_part : ∀ m ∈ marks, m.odd = 1 ∨ m.odd = 9 := by decide

/-! ## State, letters and the accept predicate -/

/-- The eight letters of the mixed grammar. -/
inductive Letter | dD | hH | oO | iI | gG | rR | lL | uU
  deriving DecidableEq

/-- The height floor of the original high tail: `r ≥ 2 ^ 141 - 1`. -/
def minR : ℚ := 2 ^ 141 - 1

theorem minR_pos : 0 < minR := by
  have : (0:ℚ) < 2 ^ 141 - 1 := by norm_num
  simpa [minR] using this

/-- `2 ^ e` and `3 ^ e` for a signed exponent. -/
def pw (b : ℕ) (e : ℤ) : ℚ :=
  if 0 ≤ e then (b : ℚ) ^ e.toNat else ((b : ℚ) ^ (-e).toNat)⁻¹

theorem pw_pos {b : ℕ} (hb : 0 < b) (e : ℤ) : 0 < pw b e := by
  have hb' : (0:ℚ) < (b : ℚ) := by exact_mod_cast hb
  unfold pw
  split
  · exact pow_pos hb' _
  · exact inv_pos.mpr (pow_pos hb' _)

/-- The denominator of the reduced fraction is invertible mod `m`.  The archive takes
`pow(den, -1, m)`, which succeeds exactly when this flag is `true`. -/
def coprimeDen (u : ℚ) (m : ℕ) : Bool := Nat.gcd u.den m == 1

/-- `rm u m = t`, written as a congruence with the denominator cleared.  Under
`coprimeDen u m` this is equivalent to the archive's `num * inv den % m == t % m`. -/
def rmEq (u : ℚ) (m : ℕ) (t : ℤ) : Bool := (u.num - t * (u.den : ℤ)) % (m : ℤ) == 0

/-- 2-adic valuation of a natural number, with fuel. -/
def v2 (fuel n : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | f + 1 => if n = 0 then 0 else if n % 2 = 1 then 0 else 1 + v2 f (n / 2)

/-- Lexicographic `(a, c) < (A, C)`, the archive's cost comparison. -/
def lexLt (a c A C : ℚ) : Bool := decide (a < A) || (decide (a = A) && decide (c < C))

theorem lexLt_le {a c A C : ℚ} (h : lexLt a c A C = true) : a ≤ A := by
  simp only [lexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- A gate form `b * r + (z + b)` is affordable at the original budget: strictly under
`38 * r` for every `r ≥ minR`, and positive.  The positivity flag `0 < b` is redundant
(every gate base is `2 ^ p * 3 ^ q` or a ninth of one) and is recorded so that the
soundness lemma below needs no extra hypothesis. -/
def gateOK (b zb : ℚ) : Bool :=
  decide (0 < b) && lexLt b zb 38 0 && decide (zb < (38 - b) * minR) &&
    decide (0 < b * minR + zb)

/-- The replayer state: the running form `x`, the exponents `p, q` of the free factor,
the binary precision used so far, and the gate forms met. -/
structure St where
  x : ℚ
  p : ℤ
  q : ℤ
  mb : ℤ
  gf : List (ℚ × ℚ)

/-- One letter's action on `(x, p, q)`: `x ↦ (mul * x + add) / div`. -/
structure Op where
  mul : ℤ
  add : ℤ
  div : ℤ
  dp : ℤ
  dq : ℤ

def tab : Letter → Op
  | .dD => ⟨2, 0, 1, 1, 0⟩
  | .hH => ⟨1, 0, 2, -1, 0⟩
  | .oO => ⟨3, 1, 2, -1, 1⟩
  | .iI => ⟨2, -1, 3, 1, -1⟩
  | .gG => ⟨9, -1, 1, 0, 2⟩
  | .rR => ⟨1, 1, 9, 0, -2⟩
  | .lL => ⟨1, -1, 2, -1, 0⟩
  | .uU => ⟨2, 1, 1, 1, 0⟩

def adv (s : St) (w : Letter) (mb : ℤ) (gf : List (ℚ × ℚ)) : St :=
  let t := tab w
  { x := ((t.mul : ℚ) * s.x + (t.add : ℚ)) / (t.div : ℚ)
    p := s.p + t.dp
    q := s.q + t.dq
    mb := mb
    gf := gf }

/-- Letters whose step reads the parity of the current form. -/
def isParity (w : Letter) : Bool :=
  decide (w = .hH) || decide (w = .oO) || decide (w = .lL) || decide (w = .uU)

/-- The two lap letters. -/
def isLap (w : Letter) : Bool := decide (w = .lL) || decide (w = .uU)

/-- The parity the letter demands: `H` is even, the others odd. -/
def parBit (w : Letter) : ℤ := if w = .hH then 0 else 1

/-- The lap selector: which of `L` / `U` the current form forces, together with the
updated binary precision.  `none` means the archive's modular inverse would fail. -/
def lapLow (phase : ℕ) (s : St) (mb1 : ℤ) : Option (Bool × ℤ) :=
  if s.x = -1 then
    some ((decide (phase % 2 = 1) != decide ((s.p + s.q) % 2 = 1)), max mb1 (1 - s.p))
  else
    let z : ℚ := s.x + 1
    let e : ℕ := v2 64 z.num.natAbs
    let u : ℚ := pw 3 ((e : ℤ) - 1) * z * pw 2 (-(e : ℤ))
    if coprimeDen u 4 && decide (e < 64) then
      some (rmEq u 4 3, max mb1 ((e : ℤ) + 2 - s.p))
    else none

/-- A gate letter: price, cost cap and the 35 marks, on both the 2-part and the odd
part, exactly as the archive verifier does it. -/
def gateStep (N : ℕ) (s : St) (z b : ℚ) (mb : ℤ) (w : Letter) : Option St :=
  let zb : ℚ := z + b
  let yb : ℚ := z + ((N : ℚ) + 1) * b
  let mb' : ℤ := marks.foldl (fun acc m => max acc ((m.e2 : ℤ) - s.p)) mb
  if gateOK b zb &&
      marks.all (fun m =>
        coprimeDen z (2 ^ m.e2) && coprimeDen yb m.odd &&
          (!rmEq z (2 ^ m.e2) (m.res : ℤ) || !rmEq yb m.odd (m.res : ℤ))) then
    some (adv s w mb' ((b, zb) :: s.gf))
  else none

/-- One letter of the replay. -/
def step (N : ℕ) (tier : ℤ) (phase : ℕ) (s : St) (w : Letter) : Option St :=
  let a : ℚ := pw 2 s.p * pw 3 s.q
  let c : ℚ := s.x + a
  let y : ℚ := s.x + ((N : ℚ) + 1) * a
  let pre : Bool :=
    decide (0 < a * minR + c) && decide (y.den % 3 ≠ 0) && decide (0 ≤ s.q + tier)
  let parOK : Bool :=
    if isParity w then coprimeDen s.x 2 && rmEq s.x 2 (parBit w) else true
  let mb1 : ℤ := if isParity w then max s.mb (1 - s.p) else s.mb
  match (if isLap w then lapLow phase s mb1 else some (true, mb1)) with
  | none => none
  | some (lo, mb2) =>
    let lapOK : Bool := if isLap w then decide (lo = decide (w = .lL)) else true
    if !(pre && parOK && lapOK) then none
    else
      match w with
      | .iI =>
        if decide (1 ≤ s.q + tier) && coprimeDen y 3 && rmEq y 3 2 then
          some (adv s w mb2 s.gf)
        else none
      | .gG =>
        if decide (2 ≤ s.q + tier) && coprimeDen y 9 && rmEq y 9 1 then
          gateStep N s s.x a mb2 w
        else none
      | .rR =>
        if decide (4 ≤ s.q + tier) && coprimeDen y 81 && rmEq y 81 8 then
          gateStep N s ((s.x + 1) / 9) (a / 9) mb2 w
        else none
      | _ => some (adv s w mb2 s.gf)

def run (N : ℕ) (tier : ℤ) (phase : ℕ) : St → List Letter → Option St
  | s, [] => some s
  | s, w :: t => (step N tier phase s w).bind (fun s' => run N tier phase s' t)

/-- The start form is `54 * r + 31`: free factor `2 ^ 1 * 3 ^ 3 = 54` and offset
`-23 + 54 = 31`. -/
def init : St := { x := -23, p := 1, q := 3, mb := 1, gf := [] }

def finalState (N : ℕ) (tier : ℤ) (phase : ℕ) (w : List Letter) : Option St :=
  if decide (1 ≤ tier) && decide (N % 3 = 1) && (decide (phase = 0) || decide (phase = 1)) then
    run N tier phase init w
  else none

/-- The free factor of a form. -/
def val (s : St) : ℚ := pw 2 s.p * pw 3 s.q

/-- The offset of a form. -/
def con (s : St) : ℚ := s.x + val s

theorem val_pos (s : St) : 0 < val s :=
  mul_pos (pw_pos (by norm_num) _) (pw_pos (by norm_num) _)

/-- The archive's accept predicate for one row. -/
def accept (N : ℕ) (tier : ℤ) (phase : ℕ) (w : List Letter) : Bool :=
  match finalState N tier phase w with
  | none => false
  | some s =>
      lexLt (val s) (con s) 1 0 && decide (con s < (1 - val s) * minR) &&
        decide (0 < val s * minR + con s) && decide (s.mb ≤ 141) &&
        s.gf.all (fun g => gateOK g.1 g.2)

/-! ## Soundness of the flags: the affine bound at every admissible height -/

/-- The one estimate behind both the gate cap and the terminal bound.  From the
lexicographic flag `a ≤ A`, the two `minR` inequalities, and `r ≥ minR`, the form
`a * r + c` is positive and strictly below `A * r` at every admissible `r`. -/
theorem form_bounds {a c r A : ℚ} (ha : 0 < a) (hle : a ≤ A)
    (h1 : c < (A - a) * minR) (h2 : 0 < a * minR + c) (hr : minR ≤ r) :
    0 < a * r + c ∧ a * r + c < A * r := by
  have hrm : (0:ℚ) ≤ r - minR := by linarith
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ a * (r - minR) := mul_nonneg ha.le hrm
    have e : a * r + c = a * (r - minR) + (a * minR + c) := by ring
    rw [e]; linarith
  · have hnn : 0 ≤ (A - a) * (r - minR) := mul_nonneg (by linarith) hrm
    have e : A * r - (a * r + c) = (A - a) * (r - minR) + ((A - a) * minR - c) := by ring
    linarith [e]

/-- Everything the accept flag buys, for one row. -/
theorem accept_sound {N : ℕ} {tier : ℤ} {phase : ℕ} {w : List Letter}
    (h : accept N tier phase w = true) :
    ∃ s : St, finalState N tier phase w = some s ∧ s.mb ≤ 141 ∧
      (∀ r : ℚ, minR ≤ r → 0 < val s * r + con s ∧ val s * r + con s < r) ∧
      (∀ g ∈ s.gf, ∀ r : ℚ, minR ≤ r →
        0 < g.1 * r + g.2 ∧ g.1 * r + g.2 < 38 * r) := by
  unfold accept at h
  rcases hfs : finalState N tier phase w with _ | s
  · rw [hfs] at h; exact absurd h (by simp)
  rw [hfs] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlex, h1⟩, h2⟩, hmb⟩, hgf⟩ := h
  refine ⟨s, rfl, hmb, ?_, ?_⟩
  · intro r hr
    have := form_bounds (val_pos s) (lexLt_le hlex) (by simpa using h1) h2 hr
    simpa using this
  · intro g hg r hr
    have hg' : gateOK g.1 g.2 = true := (List.all_eq_true.mp hgf) g hg
    simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq] at hg'
    obtain ⟨⟨⟨hb, hlx⟩, hc1⟩, hc2⟩ := hg'
    exact form_bounds hb (lexLt_le hlx) hc1 hc2 hr

/-! ## The 26 words of the patch -/

/-- Word wd1, 55 letters: `DROUORHIUDDDIDIIDIDIUORHIUDDGOOHOOOOOOHLHLOOHLHOHLHLHLI` -/
def wd1 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .dD, .dD,
   .iI, .dD, .iI, .iI, .dD, .iI, .dD, .iI, .uU, .oO, .rR, .hH,
   .iI, .uU, .dD, .dD, .gG, .oO, .oO, .hH, .oO, .oO, .oO, .oO,
   .oO, .oO, .hH, .lL, .hH, .lL, .oO, .oO, .hH, .lL, .hH, .oO,
   .hH, .lL, .hH, .lL, .hH, .lL, .iI]

/-- Word wd2, 65 letters: `DROUORDIDDDDDIDIIDIIURHHHIDDDGLOOHLOOOHOOOOOOOHLOHLOOHLOHLOHLHLHL` -/
def wd2 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .dD, .iI, .dD, .dD, .dD, .dD,
   .dD, .iI, .dD, .iI, .iI, .dD, .iI, .iI, .uU, .rR, .hH, .hH,
   .hH, .iI, .dD, .dD, .dD, .gG, .lL, .oO, .oO, .hH, .lL, .oO,
   .oO, .oO, .hH, .oO, .oO, .oO, .oO, .oO, .oO, .oO, .hH, .lL,
   .oO, .hH, .lL, .oO, .oO, .hH, .lL, .oO, .hH, .lL, .oO, .hH,
   .lL, .hH, .lL, .hH, .lL]

/-- Word wd3, 84 letters: `DROUORHIUDIDIUDIIIIIIDDDGLOOHLOOHLOOHOOHOHOOOOHLOOHOHOUDDIDIIUDIDIIIDIIUDIIIIRHHHIII` -/
def wd3 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .dD,
   .iI, .uU, .dD, .iI, .iI, .iI, .iI, .iI, .iI, .dD, .dD, .dD,
   .gG, .lL, .oO, .oO, .hH, .lL, .oO, .oO, .hH, .lL, .oO, .oO,
   .hH, .oO, .oO, .hH, .oO, .hH, .oO, .oO, .oO, .oO, .hH, .lL,
   .oO, .oO, .hH, .oO, .hH, .oO, .uU, .dD, .dD, .iI, .dD, .iI,
   .iI, .uU, .dD, .iI, .dD, .iI, .iI, .iI, .dD, .iI, .iI, .uU,
   .dD, .iI, .iI, .iI, .iI, .rR, .hH, .hH, .hH, .iI, .iI, .iI]

/-- Word wd4, 73 letters: `DROUORDIDIDIIIIDIDGOHOHLOOHOOHOHOOOOHLOOHOHOUDDIDIIUDIDIIIDIIUDIIIRHHHLHL` -/
def wd4 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .dD, .iI, .dD, .iI, .dD, .iI,
   .iI, .iI, .iI, .dD, .iI, .dD, .gG, .oO, .hH, .oO, .hH, .lL,
   .oO, .oO, .hH, .oO, .oO, .hH, .oO, .hH, .oO, .oO, .oO, .oO,
   .hH, .lL, .oO, .oO, .hH, .oO, .hH, .oO, .uU, .dD, .dD, .iI,
   .dD, .iI, .iI, .uU, .dD, .iI, .dD, .iI, .iI, .iI, .dD, .iI,
   .iI, .uU, .dD, .iI, .iI, .iI, .rR, .hH, .hH, .hH, .lL, .hH,
   .lL]

/-- Word wd5, 58 letters: `DROUORDIDIDIIUDIIDIIIDGLHOOOOHLOOOOOOOOHLOHLOOHLOHLOHLHLHL` -/
def wd5 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .dD, .iI, .dD, .iI, .dD, .iI,
   .iI, .uU, .dD, .iI, .iI, .dD, .iI, .iI, .iI, .dD, .gG, .lL,
   .hH, .oO, .oO, .oO, .oO, .hH, .lL, .oO, .oO, .oO, .oO, .oO,
   .oO, .oO, .oO, .hH, .lL, .oO, .hH, .lL, .oO, .oO, .hH, .lL,
   .oO, .hH, .lL, .oO, .hH, .lL, .hH, .lL, .hH, .lL]

/-- Word wd6, 108 letters: `DROUORHIUDIDIDIDIDIIIDDGOOHOOHOOHOOHLOHLHUDIIIIIIIIDGLIIGHOHOOOOHOOHOHLOHOHLHLDIIDIIDIIDIDGOHOHOHOOHLHOHLHLH` -/
def wd6 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .dD,
   .iI, .dD, .iI, .dD, .iI, .dD, .iI, .iI, .iI, .dD, .dD, .gG,
   .oO, .oO, .hH, .oO, .oO, .hH, .oO, .oO, .hH, .oO, .oO, .hH,
   .lL, .oO, .hH, .lL, .hH, .uU, .dD, .iI, .iI, .iI, .iI, .iI,
   .iI, .iI, .iI, .dD, .gG, .lL, .iI, .iI, .gG, .hH, .oO, .hH,
   .oO, .oO, .oO, .oO, .hH, .oO, .oO, .hH, .oO, .hH, .lL, .oO,
   .hH, .oO, .hH, .lL, .hH, .lL, .dD, .iI, .iI, .dD, .iI, .iI,
   .dD, .iI, .iI, .dD, .iI, .dD, .gG, .oO, .hH, .oO, .hH, .oO,
   .hH, .oO, .oO, .hH, .lL, .hH, .oO, .hH, .lL, .hH, .lL, .hH]

/-- Word wd7, 100 letters: `DROUORHIUDIDIDIDIIIDDGOOHOOHOOHOOHOHLOHOHLHLDIIDIIDIIDIUDIIDIIIDDGOOHOOHOHLOHOOHLOOOHOHOHOOHLHOHLHLH` -/
def wd7 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .dD,
   .iI, .dD, .iI, .dD, .iI, .iI, .iI, .dD, .dD, .gG, .oO, .oO,
   .hH, .oO, .oO, .hH, .oO, .oO, .hH, .oO, .oO, .hH, .oO, .hH,
   .lL, .oO, .hH, .oO, .hH, .lL, .hH, .lL, .dD, .iI, .iI, .dD,
   .iI, .iI, .dD, .iI, .iI, .dD, .iI, .uU, .dD, .iI, .iI, .dD,
   .iI, .iI, .iI, .dD, .dD, .gG, .oO, .oO, .hH, .oO, .oO, .hH,
   .oO, .hH, .lL, .oO, .hH, .oO, .oO, .hH, .lL, .oO, .oO, .oO,
   .hH, .oO, .hH, .oO, .hH, .oO, .oO, .hH, .lL, .hH, .oO, .hH,
   .lL, .hH, .lL, .hH]

/-- Word wd8, 56 letters: `DROUORHIUDIIUDIIIUDIDGOHOHOOOHOOOOOOHLOHLOOHLOHLOHLHLHLI` -/
def wd8 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .iI,
   .uU, .dD, .iI, .iI, .iI, .uU, .dD, .iI, .dD, .gG, .oO, .hH,
   .oO, .hH, .oO, .oO, .oO, .hH, .oO, .oO, .oO, .oO, .oO, .oO,
   .hH, .lL, .oO, .hH, .lL, .oO, .oO, .hH, .lL, .oO, .hH, .lL,
   .oO, .hH, .lL, .hH, .lL, .hH, .lL, .iI]

/-- Word wd9, 78 letters: `DROUORHIUDIIDDIDIDIDIIIDGLHOOOOOOOOOHOOOHLOHLHLHLIIDIIDIUDDIDIUDIIUDIIIURHHHHL` -/
def wd9 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .iI,
   .dD, .dD, .iI, .dD, .iI, .dD, .iI, .dD, .iI, .iI, .iI, .dD,
   .gG, .lL, .hH, .oO, .oO, .oO, .oO, .oO, .oO, .oO, .oO, .oO,
   .hH, .oO, .oO, .oO, .hH, .lL, .oO, .hH, .lL, .hH, .lL, .hH,
   .lL, .iI, .iI, .dD, .iI, .iI, .dD, .iI, .uU, .dD, .dD, .iI,
   .dD, .iI, .uU, .dD, .iI, .iI, .uU, .dD, .iI, .iI, .iI, .uU,
   .rR, .hH, .hH, .hH, .hH, .lL]

/-- Word wd10, 68 letters: `DROUORHIUDIIIIDDDIDDGLOHLOHLOHLOHOOHOOHOUODDDDIDIIIIUDIDIIDIIIIRHHHH` -/
def wd10 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .iI,
   .iI, .iI, .dD, .dD, .dD, .iI, .dD, .dD, .gG, .lL, .oO, .hH,
   .lL, .oO, .hH, .lL, .oO, .hH, .lL, .oO, .hH, .oO, .oO, .hH,
   .oO, .oO, .hH, .oO, .uU, .oO, .dD, .dD, .dD, .dD, .iI, .dD,
   .iI, .iI, .iI, .iI, .uU, .dD, .iI, .dD, .iI, .iI, .dD, .iI,
   .iI, .iI, .iI, .rR, .hH, .hH, .hH, .hH]

/-- Word wd11, 63 letters: `DROUORHIUDIUDDIDIUDIUORHLIDDGOOHLOOOHOOOOOOHLOHLOOHLOHLOHLHLHLI` -/
def wd11 : List Letter :=
  [.dD, .rR, .oO, .uU, .oO, .rR, .hH, .iI, .uU, .dD, .iI, .uU,
   .dD, .dD, .iI, .dD, .iI, .uU, .dD, .iI, .uU, .oO, .rR, .hH,
   .lL, .iI, .dD, .dD, .gG, .oO, .oO, .hH, .lL, .oO, .oO, .oO,
   .hH, .oO, .oO, .oO, .oO, .oO, .oO, .hH, .lL, .oO, .hH, .lL,
   .oO, .oO, .hH, .lL, .oO, .hH, .lL, .oO, .hH, .lL, .hH, .lL,
   .hH, .lL, .iI]

/-! ## The 26 rows: class mod `3 ^ 10`, physical phase 1, tier 10 -/

def rows : List (ℕ × List Letter) :=
  [(35839, wd1), (51148, wd2), (8995, wd3),
   (10156, wd4), (29839, wd4), (8320, wd5),
   (15916, wd6), (35599, wd6), (55282, wd6),
   (24502, wd7), (44185, wd7), (11380, wd7),
   (31063, wd7), (50746, wd7), (24658, wd8),
   (44341, wd8), (18097, wd8), (57463, wd8),
   (15730, wd9), (3877, wd10), (41686, wd11),
   (8881, wd11), (28564, wd11), (48247, wd11),
   (35125, wd11), (54808, wd11)]

theorem rows_length : rows.length = 26 := by rfl

/-- The 26 classes are distinct residues mod `3 ^ 10`, each `1` mod `3`, as the
partition requires. -/
theorem rows_classes :
    (rows.map (fun p => p.1)).Nodup ∧ ∀ p ∈ rows, p.1 < 59049 ∧ p.1 % 3 = 1 := by
  refine ⟨by decide, by decide⟩

/-! ### One kernel replay per row -/

theorem row_35839 : accept 35839 10 1 wd1 = true := by decide +kernel
theorem row_51148 : accept 51148 10 1 wd2 = true := by decide +kernel
theorem row_8995 : accept 8995 10 1 wd3 = true := by decide +kernel
theorem row_10156 : accept 10156 10 1 wd4 = true := by decide +kernel
theorem row_29839 : accept 29839 10 1 wd4 = true := by decide +kernel
theorem row_8320 : accept 8320 10 1 wd5 = true := by decide +kernel
theorem row_15916 : accept 15916 10 1 wd6 = true := by decide +kernel
theorem row_35599 : accept 35599 10 1 wd6 = true := by decide +kernel
theorem row_55282 : accept 55282 10 1 wd6 = true := by decide +kernel
theorem row_24502 : accept 24502 10 1 wd7 = true := by decide +kernel
theorem row_44185 : accept 44185 10 1 wd7 = true := by decide +kernel
theorem row_11380 : accept 11380 10 1 wd7 = true := by decide +kernel
theorem row_31063 : accept 31063 10 1 wd7 = true := by decide +kernel
theorem row_50746 : accept 50746 10 1 wd7 = true := by decide +kernel
theorem row_24658 : accept 24658 10 1 wd8 = true := by decide +kernel
theorem row_44341 : accept 44341 10 1 wd8 = true := by decide +kernel
theorem row_18097 : accept 18097 10 1 wd8 = true := by decide +kernel
theorem row_57463 : accept 57463 10 1 wd8 = true := by decide +kernel
theorem row_15730 : accept 15730 10 1 wd9 = true := by decide +kernel
theorem row_3877 : accept 3877 10 1 wd10 = true := by decide +kernel
theorem row_41686 : accept 41686 10 1 wd11 = true := by decide +kernel
theorem row_8881 : accept 8881 10 1 wd11 = true := by decide +kernel
theorem row_28564 : accept 28564 10 1 wd11 = true := by decide +kernel
theorem row_48247 : accept 48247 10 1 wd11 = true := by decide +kernel
theorem row_35125 : accept 35125 10 1 wd11 = true := by decide +kernel
theorem row_54808 : accept 54808 10 1 wd11 = true := by decide +kernel

theorem rows_accept : rows.all (fun p => accept p.1 10 1 p.2) = true := by
  simp only [rows, List.all_cons, List.all_nil, row_35839, row_51148, row_8995, row_10156, row_29839, row_8320,
    row_15916, row_35599, row_55282, row_24502, row_44185, row_11380,
    row_31063, row_50746, row_24658, row_44341, row_18097, row_57463,
    row_15730, row_3877, row_41686, row_8881, row_28564, row_48247,
    row_35125, row_54808]
  rfl

/-! ## The exported statement -/

/-- **Twenty-six literal-M35 mixed phase-one words.**  For every row `(N, w)` of the
patch of `n-61f347c1ec`, the literal-M35 word verifier accepts `w` at the class `N` mod
`3 ^ 10` in physical phase 1 at tier 10, using binary precision at most 141; every gate
form of `w` is positive and strictly under the original `38 * r` cap, and the terminal
form `a * r + c` satisfies `0 < a * r + c < r`, for every rational `r ≥ 2 ^ 141 - 1`. -/
theorem literalM35_phaseOne_words :
    ∀ p ∈ rows, ∃ s : St, finalState p.1 10 1 p.2 = some s ∧ s.mb ≤ 141 ∧
      (∀ r : ℚ, minR ≤ r → 0 < val s * r + con s ∧ val s * r + con s < r) ∧
      (∀ g ∈ s.gf, ∀ r : ℚ, minR ≤ r →
        0 < g.1 * r + g.2 ∧ g.1 * r + g.2 < 38 * r) := by
  intro p hp
  exact accept_sound (List.all_eq_true.mp rows_accept p hp)

#print axioms literalM35_phaseOne_words
#print axioms rows_accept
#print axioms rows_classes
#print axioms marks_eq_m35
#print axioms form_bounds
#print axioms accept_sound

end LiteralM35MixedPhaseOneWords
end CollatzConjecture
