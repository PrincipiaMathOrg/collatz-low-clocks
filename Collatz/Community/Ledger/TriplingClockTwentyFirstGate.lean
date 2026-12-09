import Collatz.Community.Ledger.TriplingClockTwentyReverseSieve
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq

/-! The ordinary affine component of a clock-20 upper arm. -/

namespace CollatzConjecture.TriplingClockTwentyFirstGate

open TriplingClockTwentyReverseSieve (Reach twice inverseOdd NoExit)
open private scan scan_sound from Collatz.Community.Ledger.TriplingClockTwentyReverseSieve

abbrev Form := TriplingClockTwentyReverseSieve.Form

inductive ReverseOp
  | double | odd
  deriving DecidableEq

def reverseMove (x : Form) : ReverseOp → Option Form
  | .double => twice x
  | .odd => inverseOdd x

private def forward (x : Form) : Option Form :=
  if x.2 % 2 = 0 then
    if x.1 % 2 = 0 then some (x.1 / 2, x.2 / 2)
    else some ((3 * x.1 + 1) / 2, 3 * x.2 / 2)
  else none

/-- One of the four ordinary instructions of TriplingAffineRoute. -/
def OrdinaryStep (x y : Form) : Prop :=
  forward x = some y ∨ ∃ op : ReverseOp, reverseMove x op = some y

def Component := Relation.ReflTransGen OrdinaryStep

private theorem reverse_forward {x y : Form} (op : ReverseOp)
    (moved : reverseMove x op = some y) : forward y = some x := by
  obtain ⟨a,s⟩ := x
  cases op with
  | double =>
    have eq : (2*a,2*s) = y := Option.some.inj moved
    subst y
    exact show (if (2*s)%2=0 then
      if (2*a)%2=0 then some ((2*a)/2,(2*s)/2)
      else some ((3*(2*a)+1)/2,3*(2*s)/2) else none) = _ by
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact congrArg some (Prod.ext (by dsimp; omega) (by dsimp; omega))
  | odd =>
    simp only [reverseMove, inverseOdd] at moved
    split at moved
    next residue =>
      have eq : ((2*a-1)/3,2*s/3) = y := Option.some.inj moved
      subst y
      rcases residue with ⟨ha,hs⟩
      dsimp [forward]
      have even : (2*s/3)%2 = 0 := by omega
      have odd : ¬ ((2*a-1)/3)%2 = 0 := by omega
      rw [ite_eq_left even, ite_eq_right odd]
      exact congrArg some (Prod.ext (by dsimp; omega) (by dsimp; omega))
    next => contradiction

private theorem forward_reverse {x y : Form} (moved : forward x = some y) :
    ∃ op, reverseMove y op = some x := by
  obtain ⟨a,s⟩ := x
  simp only [forward] at moved
  split at moved
  next hs =>
    split at moved
    next ha =>
      have eq : (a/2,s/2) = y := Option.some.inj moved
      subst y
      refine ⟨.double, ?_⟩
      simp only [reverseMove, twice]
      exact congrArg some (Prod.ext (by dsimp; omega) (by dsimp; omega))
    next ha =>
      have eq : ((3*a+1)/2,3*s/2) = y := Option.some.inj moved
      subst y
      refine ⟨.odd, ?_⟩
      simp only [reverseMove, inverseOdd]
      have allowed : ((3*a+1)/2)%3 = 2 ∧ (3*s/2)%3 = 0 := by omega
      rw [ite_eq_left allowed]
      exact congrArg some (Prod.ext (by dsimp; omega) (by dsimp; omega))
  next => contradiction

private theorem ordinary_cases {x y : Form} (h : OrdinaryStep x y) :
    forward x = some y ∨ ∃ op, reverseMove x op = some y := h

inductive InverseTree (root : Form) : Form → Prop
  | here : InverseTree root root
  | step {x y} (path : InverseTree root x) (op : ReverseOp)
      (moved : reverseMove x op = some y) : InverseTree root y

private theorem inverseTree_forward {root x y : Form} (terminal : root.2 % 2 = 1)
    (path : InverseTree root x) (moved : forward x = some y) : InverseTree root y := by
  cases path with
  | here =>
    have noStep : ¬root.2 % 2 = 0 := by omega
    simp [forward, noStep] at moved
  | step previous op backwards =>
    have returns := reverse_forward op backwards
    rw [returns] at moved
    obtain rfl := Option.some.inj moved
    exact previous

/-- From an odd-stride terminal, inverse reachability is closed under every ordinary move. -/
theorem component_in_inverseTree {root x y : Form} (terminal : root.2 % 2 = 1)
    (start : InverseTree root x) (path : Component x y) : InverseTree root y := by
  induction path with
  | refl => exact start
  | tail _ step ih =>
    rcases ordinary_cases step with moved | ⟨op,moved⟩
    · exact inverseTree_forward terminal ih moved
    · exact .step ih op moved

def reverseWalk (x : Form) : List ReverseOp → Option Form
  | [] => some x
  | op :: rest => (reverseMove x op).bind (fun y => reverseWalk y rest)

private theorem reverseWalk_append (x : Form) (first last : List ReverseOp) :
    reverseWalk x (first ++ last) = (reverseWalk x first).bind (fun y => reverseWalk y last) := by
  induction first generalizing x with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.cons_append, reverseWalk]
    cases reverseMove x op with
    | none => rfl
    | some y => exact ih y

private theorem inverseTree_word {root x : Form} (path : InverseTree root x) :
    ∃ word, reverseWalk root word = some x := by
  induction path with
  | here => exact ⟨[], rfl⟩
  | step _ op moved ih =>
    obtain ⟨word,found⟩ := ih
    refine ⟨word ++ [op], ?_⟩
    rw [reverseWalk_append, found]
    simp [reverseWalk, moved]

private theorem word_inverseTree {root x : Form} {word : List ReverseOp}
    (path : reverseWalk root word = some x) : InverseTree root x := by
  induction word using List.reverseRecOn generalizing x with
  | nil =>
    obtain rfl := Option.some.inj path
    exact .here
  | append_singleton word op ih =>
    rw [reverseWalk_append] at path
    cases found : reverseWalk root word with
    | none => simp [found] at path
    | some y =>
      have moved : reverseMove y op = some x := by simpa [found, reverseWalk] using path
      exact .step (ih found) op moved

private def doubles : List ReverseOp → ℕ
  | [] => 0
  | .double :: rest => doubles rest + 1
  | .odd :: rest => doubles rest

private def oddInverses : List ReverseOp → ℕ
  | [] => 0
  | .double :: rest => oddInverses rest
  | .odd :: rest => oddInverses rest + 1

private theorem reverse_length (word : List ReverseOp) :
    word.length = doubles word + oddInverses word := by
  induction word with
  | nil => rfl
  | cons op rest ih => cases op <;> simp only [List.length_cons, doubles, oddInverses] <;> omega

private theorem word_stride {root x : Form} {bits oddPower : ℕ}
    (shape : root.2 = 2 ^ bits * 3 ^ oddPower) {word : List ReverseOp}
    (path : reverseWalk root word = some x) :
    oddInverses word ≤ oddPower ∧
      x.2 = 2 ^ (bits + doubles word + oddInverses word) * 3 ^ (oddPower - oddInverses word) := by
  induction word generalizing root bits oddPower with
  | nil =>
    obtain rfl := Option.some.inj path
    simpa [doubles, oddInverses] using shape
  | cons op rest ih =>
    cases op with
    | double =>
      change reverseWalk (2*root.1,2*root.2) rest = some x at path
      have next : (2*root.1,2*root.2).2 = 2 ^ (bits + 1) * 3 ^ oddPower := by
        dsimp
        rw [shape, pow_succ]
        ring
      obtain ⟨bound, out⟩ := ih next path
      refine ⟨bound, ?_⟩
      simp only [doubles, oddInverses]
      rw [show bits + (doubles rest + 1) + oddInverses rest =
        bits + 1 + doubles rest + oddInverses rest by omega]
      exact out
    | odd =>
      simp only [reverseWalk, reverseMove, inverseOdd] at path
      split at path
      next enabled =>
        change reverseWalk ((2*root.1-1)/3,2*root.2/3) rest = some x at path
        cases oddPower with
        | zero =>
          have div : 3 ∣ root.2 := Nat.dvd_of_mod_eq_zero enabled.2
          rw [shape, pow_zero, mul_one] at div
          have : 3 ∣ (2:ℕ) := Nat.prime_three.dvd_of_dvd_pow div
          exact False.elim ((by decide : ¬ 3 ∣ (2:ℕ)) this)
        | succ h =>
          have next : ((2*root.1-1)/3,2*root.2/3).2 = 2 ^ (bits + 1) * 3 ^ h := by
            dsimp
            rw [shape, pow_succ (3:ℕ), pow_succ (2:ℕ)]
            rw [show 2*(2^bits*(3^h*3)) = (2^bits*2*3^h)*3 by ring]
            omega
          obtain ⟨bound, out⟩ := ih next path
          simp only [doubles, oddInverses]
          refine ⟨by omega, ?_⟩
          rw [show bits + doubles rest + (oddInverses rest + 1) =
            bits + 1 + doubles rest + oddInverses rest by omega,
            show h.succ - (oddInverses rest + 1) = h - oddInverses rest by omega]
          exact out
      next => contradiction

private theorem stride_floor {root x : Form} {bits h : ℕ}
    (shape : root.2 = 2 ^ bits * 3 ^ h) {word : List ReverseOp}
    (path : reverseWalk root word = some x) :
    2 ^ (bits + doubles word + h) ≤ x.2 := by
  obtain ⟨le, out⟩ := word_stride shape path
  let i := oddInverses word
  calc
    _ = 2 ^ (bits + doubles word + i) * 2 ^ (h-i) := by
      rw [← pow_add, show bits + doubles word + i + (h-i) = bits + doubles word + h by omega]
    _ ≤ 2 ^ (bits + doubles word + i) * 3 ^ (h-i) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = x.2 := out.symm

def upper (B : Form) : Form := (9*B.1-1,9*B.2)

/-- A possible interval endpoint, a forward gate, and a reverse gate are tested at their slopes. -/
abbrev NoFirstGate (B x : Form) : Prop := NoExit B.1 B.2 x

private theorem above_band {B x : Form} (big : 9*B.2 < x.2) : NoFirstGate B x := by
  unfold NoFirstGate NoExit
  exact ⟨by omega, fun h => by omega, fun h => by omega⟩

private theorem word_budget {B root x : Form} {bits e h : ℕ} {word : List ReverseOp}
    (rootStride : root.2 = 2 ^ bits * 3 ^ h)
    (small : x.2 ≤ 9 * B.2) (cut : 9*B.2 < 2 ^ (bits + (e+1) + h))
    (path : reverseWalk root word = some x) : doubles word ≤ e ∧ oddInverses word ≤ h := by
  refine ⟨?_, (word_stride rootStride path).1⟩
  by_contra! tooMany
  have large : 2 ^ (bits + (e+1) + h) ≤ 2 ^ (bits + doubles word + h) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have lower := large.trans ((stride_floor rootStride path).trans small)
  omega

private def gateCheck (B x : Form) : Bool :=
  if 9*B.2 < x.2 then true else
    decide (B.2 < 38*x.2 ∧
      ¬ (x.1 % 9 = 1 ∧ x.2 % 9 = 0 ∧ x.2 ≤ B.2) ∧
      (x.1 % 81 = 8 ∧ x.2 % 81 = 0 ∧ x.2 ≤ 9*B.2 → x = upper B))

private theorem gateCheck_sound {B x : Form} (pass : gateCheck B x = true) :
    NoFirstGate B x := by
  unfold gateCheck at pass
  split at pass
  next big => exact above_band big
  next => unfold NoFirstGate NoExit; exact of_decide_eq_true pass

private theorem reach_of_word {root x : Form} {e h : ℕ} {word : List ReverseOp}
    (dBound : doubles word ≤ e) (iBound : oddInverses word ≤ h)
    (path : reverseWalk root word = some x) : Reach twice inverseOdd e h root x := by
  induction word generalizing root e h with
  | nil =>
    obtain rfl := Option.some.inj path
    exact .here
  | cons op rest ih =>
    cases op with
    | double =>
      cases e with
      | zero => simp [doubles] at dBound
      | succ e =>
        change reverseWalk (2*root.1,2*root.2) rest = some x at path
        apply Reach.viaD (D := twice) (I := inverseOdd) rfl (ih _ iBound path)
        simp only [doubles] at dBound
        omega
    | odd =>
      cases h with
      | zero => simp [oddInverses] at iBound
      | succ h =>
        cases edge : inverseOdd root with
        | none => simp [reverseWalk,reverseMove,edge] at path
        | some y =>
          have restPath : reverseWalk y rest = some x := by
            simpa [reverseWalk,reverseMove,edge] using path
          apply Reach.viaI edge (ih dBound _ restPath)
          simp only [oddInverses] at iBound
          omega

private def checkTree (B root : Form) (e h : ℕ) (allowI : Bool) : Bool :=
  if allowI then scan twice inverseOdd (gateCheck B) (e+h) e h root else
    gateCheck B root &&
      match e with
      | 0 => true
      | e+1 => scan twice inverseOdd (gateCheck B) (e+h) e h (2*root.1,2*root.2)

private def initialAllowed (allowI : Bool) : List ReverseOp → Prop
  | .odd :: _ => allowI = true
  | _ => True

private theorem checkTree_sound {B root x : Form} {e h : ℕ} {allowI : Bool}
    (checked : checkTree B root e h allowI = true) {word : List ReverseOp}
    (dBound : doubles word ≤ e) (iBound : oddInverses word ≤ h)
    (allowed : initialAllowed allowI word) (path : reverseWalk root word = some x) :
    NoFirstGate B x := by
  cases allowI with
  | true =>
    have passed : scan twice inverseOdd (gateCheck B) (e+h) e h root = true := by
      simpa [checkTree] using checked
    exact gateCheck_sound (scan_sound (reach_of_word dBound iBound path) _ le_rfl passed)
  | false =>
    cases word with
    | nil =>
      obtain rfl := Option.some.inj path
      simp only [checkTree, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at checked
      exact gateCheck_sound checked.1
    | cons op rest =>
      cases op with
      | odd => contradiction
      | double =>
        cases e with
        | zero => simp [doubles] at dBound
        | succ e =>
          change reverseWalk (2*root.1,2*root.2) rest = some x at path
          have passed : scan twice inverseOdd (gateCheck B) (e+h) e h (2*root.1,2*root.2) = true := by
            exact ((Bool.and_eq_true_iff.mp (show (gateCheck B root &&
              scan twice inverseOdd (gateCheck B) (e+h) e h (2*root.1,2*root.2)) = true from checked)).2)
          have dRest : doubles rest ≤ e := by simp only [doubles] at dBound; omega
          exact gateCheck_sound (scan_sound (reach_of_word dRest iBound path) _ le_rfl passed)

private theorem named_row_from_sieve {B root x : Form} {e h : ℕ}
    (rootStride : root.2 = 3 ^ h) (terminal : root.2 % 2 = 1)
    (depthCut : 9*B.2 < 2 ^ (0 + (e+1) + h))
    (start : InverseTree root (upper B))
    (sieve : ∀ {x}, Reach twice inverseOdd e h root x → NoFirstGate B x)
    (path : Component (upper B) x) : NoFirstGate B x := by
  by_cases big : 9*B.2 < x.2
  · exact above_band big
  · have lifted : root.2 = 2 ^ 0 * 3 ^ h := by simpa using rootStride
    obtain ⟨word, found⟩ := inverseTree_word (component_in_inverseTree terminal start path)
    obtain ⟨down, odd⟩ := word_budget lifted (by omega) depthCut found
    exact sieve (reach_of_word down odd found)

/-- The full ordinary component in the named depth-29 row has no payable first gate. -/
theorem noFirstGate29 {x : Form}
    (path : Component (upper (9992981759131648,10133099161583616)) x) : NoFirstGate (9992981759131648,10133099161583616) x := by
  let terminal : Form := (16446574721217581,16677181699666569)
  have start : InverseTree terminal (upper (9992981759131648,10133099161583616)) :=
    word_inverseTree (word := [.odd] ++ List.replicate 20 .double ++ List.replicate 29 .odd) (by decide +kernel)
  exact named_row_from_sieve (e := 22) (h := 34)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) start
    TriplingClockTwentyReverseSieve.noExit29 path

/-- The full ordinary component in the named depth-39 row has no payable first gate. -/
theorem noFirstGate39 {x : Form}
    (path : Component (upper (2792667725330120704,10376293541461622784)) x) : NoFirstGate (2792667725330120704,10376293541461622784) x := by
  let terminal : Form := (795121467328402264907,2954312706550833698643)
  have start : InverseTree terminal (upper (2792667725330120704,10376293541461622784)) :=
    word_inverseTree (word := [.odd] ++ List.replicate 18 .double ++ [.odd] ++ [.double] ++ List.replicate 39 .odd) (by decide +kernel)
  exact named_row_from_sieve (e := 21) (h := 45)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) start
    TriplingClockTwentyReverseSieve.noExit39 path

end CollatzConjecture.TriplingClockTwentyFirstGate

#print axioms CollatzConjecture.TriplingClockTwentyFirstGate.noFirstGate29
#print axioms CollatzConjecture.TriplingClockTwentyFirstGate.noFirstGate39
