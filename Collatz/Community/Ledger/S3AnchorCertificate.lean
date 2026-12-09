import Collatz.Community.Ledger.UniformRiseWindowBounds
import Collatz.Community.Ledger.MarshallTwoRiseCheck

/-!
Spaced-anchor finite rise certificate; full universal S3 remains OPEN.
The main row target is N28370425,B29079687, with no assumptions on the
odd cofactors or positive fall lengths. This does not prove170 or Collatz.

ORIGINAL CREDITS / CHANGE NOTICE (Apache-2.0 section4(b)):
Justin Alick (original work), Lee Marshall (additions, generated with
Claude under his direction), original physical/Run/affine/budget authors,
and C4's exact upstream import integration retain their full credits.
Upstream collatz-m-cycles commit4c5dfafd793e408578ef41d1608aee876587e40d.
The TwoRiseCheck2/3 MATHEMATICAL proof bodies below are retained; their
namespace is relocated from Collatz.TwoRise2 to S3AnchorKernel and their
imports point to the accepted canonical MarshallTwoRiseCheck29ed body.
This avoids taking C4's canonical parent destination or declaration names.
The algebraic block transport, spaced evaluator loop, modular power
correctness proof, finite instantiation and row integration are new clients.
Original LICENSE/NOTICE/provenance and complete sources accompany the
review packet. GPT-6.1-Sol. No publication priority claim for upstream math.
-/

/-!
An algebraic block client of the Alick/Marshall fixed-first-rise checker.
All original Run / weighted-budget / checker author credits are retained.
This theorem does not prove full S3, and contains no evaluated table row.
GPT-6.1-Sol.
-/
namespace CollatzConjecture.S3AnchorBlocks

set_option autoImplicit false
set_option maxHeartbeats 5000000
open Collatz.TwoRise

/-- Moving `j` initial rises into the odd cofactor costs at most `σ` bits
of source ceiling whenever `3^j ≤ 2^(j+σ)`. -/
theorem anchor_height {a j σ t N : ℕ}
    (hp : (3:ℕ)^j ≤ 2^(j+σ))
    (hs : (2:ℕ)^(a+j)*t ≤ 2^N) :
    (2:ℕ)^a*(3^j*t) ≤ 2^(N+σ) := by
  apply Nat.le_of_mul_le_mul_right (c := (2:ℕ)^j) (hc := Nat.two_pow_pos j)
  calc
    (2:ℕ)^a*(3^j*t)*2^j ≤ 2^a*(2^(j+σ)*t)*2^j := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp))
    _ = (2^(a+j)*t*2^σ)*2^j := by simp only [pow_add];ring
    _ ≤ (2^N*2^σ)*2^j := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
    _ = 2^(N+σ)*2^j := by rw [pow_add]

/-- A cheap rational bound valid for every offset in a block. -/
theorem block_height {j h σ : ℕ} (hj : j≤h) (hσ : 3*h≤5*σ) :
    (3:ℕ)^j≤2^(j+σ) := by
  apply AlgebraicCofactorBudget.pow_compare (p:=8) (q:=5) (by decide) (by norm_num)
  omega

/-- One fixed-first-rise bound at an inflated height proves an entire
closed block of original first rises, for all odd cofactors and falls. -/
theorem block_sound {N B a0 h σ a : ℕ}
    (hσ : 3*h≤5*σ) (hhB : h≤B)
    (ha0 : a0≤a) (hah : a≤a0+h)
    (hc : PairCond (N+σ) (B-h) a0) : PairCond N B a := by
  intro t e b u ht hs he hrel
  let j:=a-a0
  have haj : a=a0+j := by dsimp [j];omega
  have hj : j≤h := by dsimp [j];omega
  have hodd : (3^j*t)%2=1 := by
    simp [Nat.mul_mod,Nat.pow_mod,ht]
  have hs' : (2:ℕ)^a0*(3^j*t)≤2^(N+σ) := by
    apply anchor_height (block_height hj hσ)
    simpa only [←haj] using hs
  have hrel' : (3:ℕ)^a0*(3^j*t)+2^e=2^(e+b)*u+1 := by
    have hr : (3:ℕ)^a0*(3^j*t)=3^a*t := by rw [haj,pow_add];ring
    rwa [hr]
  have hb:=hc (3^j*t) e b u hodd hs' he hrel'
  omega

/-- The zero-rise anchor has no excess-rise budget. -/
theorem zero_anchor (N : ℕ) : PairCond N N 0 := by
  intro t e b u ht hs he hr
  simp only [pow_zero,one_mul] at hs hr
  have hu : 0<u := by
    by_contra! hu
    have ht' : 0<t := by omega
    have hp : 1<(2:ℕ)^e := by
      simpa using Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) he
    have hu0 : u=0 := by omega
    simp [hu0] at hr
    omega
  have hu1 : 1≤u := hu
  have hx : 1≤(2:ℕ)^e := Nat.one_le_two_pow
  have hy : 1≤(2:ℕ)^b := Nat.one_le_two_pow
  have hz := Nat.mul_le_mul_left ((2:ℕ)^(e+b)) hu1
  rw [mul_one,pow_add] at hz
  rw [pow_add] at hr
  have hm := Nat.mul_le_mul_right ((2:ℕ)^e-1) hy
  have htbound : (2:ℕ)^b≤t := by nlinarith
  simp only [Nat.zero_add]
  by_contra! hn
  have hp := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hn
  omega

/-- A symbolic prefix: no inverse, bit pattern, or trajectory evaluation. -/
theorem prefix_sound {N K M σ a : ℕ}
    (hσ : 3*M≤5*σ) (hK : M+σ≤K) (ha : a≤M) :
    PairCond N (N+K) a := by
  apply block_sound (a0:=0) (h:=M) hσ (by omega) (by omega) (by omega)
  intro t e b u ht hs he hr
  have hb:=zero_anchor (N+σ) t e b u ht hs he hr
  omega

/-- The closed anchor blocks tile a consecutive interval. The lower
endpoint is inclusive and the upper endpoint is exclusive. -/
theorem range_of_anchors {N B top h σ cnt : ℕ}
    (hcnt : 0<cnt) (hsize : (cnt-1)*(h+1)≤top)
    (hσ : 3*h≤5*σ) (hhB : h≤B)
    (hc : ∀ r, r<cnt → PairCond (N+σ) (B-h) (top-r*(h+1))) :
    RangeCond N B (top+h+1-cnt*(h+1)) (top+h+1) := by
  intro a hal hah _
  let s:=h+1
  let w:=top+h-a
  let r:=w/s
  have hs : 0<s := by dsimp [s];omega
  have hw : w<cnt*s := by dsimp [w,s];omega
  have hd : r*s+w%s=w := by
    dsimp [r]
    simpa [Nat.mul_comm] using Nat.div_add_mod w s
  have hm : w%s<s := Nat.mod_lt w hs
  have hr : r<cnt := by
    by_contra! hr
    have hh:=Nat.mul_le_mul_right s hr
    omega
  have hrt : r*s≤top := by
    have hh:=Nat.mul_le_mul_right s (by omega : r≤cnt-1)
    dsimp [s] at hh ⊢
    omega
  have hlow : top-r*s≤a := by dsimp [w,s] at *;omega
  have hhigh : a≤top-r*s+h := by dsimp [w,s] at *;omega
  exact block_sound hσ hhB hlow hhigh (hc r hr)

end CollatzConjecture.S3AnchorBlocks

#print axioms CollatzConjecture.S3AnchorBlocks.anchor_height
#print axioms CollatzConjecture.S3AnchorBlocks.block_height
#print axioms CollatzConjecture.S3AnchorBlocks.block_sound
#print axioms CollatzConjecture.S3AnchorBlocks.zero_anchor
#print axioms CollatzConjecture.S3AnchorBlocks.prefix_sound
#print axioms CollatzConjecture.S3AnchorBlocks.range_of_anchors


/-
C1 import-only integration notice. C4's exact Alick/Marshall Check2/3
port is retained below, with only imports redirected to the identical
original Collatz.TwoRiseCheck already used by this workspace's Run adapter.
Original Apache-2.0 license and all author credits are retained. No
mathematical declaration or proof body is changed.
-/
/-
LOCAL CHANGE NOTICE (Apache-2.0, section 4(b))
Vendored Alick/Marshall checker: Collatz/TwoRiseCheck2.lean
https://github.com/LeeMarshall1113/collatz-m-cycles, commit
4c5dfafd793e408578ef41d1608aee876587e40d (Apache-2.0).
Local changes: import redirect to unchanged locally vendored checker,
this notice, and diagnostic commands. Mathematical declarations and proof
bodies are unchanged. Original bytes and hash retained in kernel-plan.
-/


/-!
# A linear-time two-rise checker (`AllPairs N B` for large `N`)

`TwoRise.rangeOK` spends almost all of its kernel time in the direct test `directOK`: a product of
the `W`-bit number `c = 3^{−k₀} mod 2^W` by a `j`-bit number and a division by `2^j`, run at every
candidate `ℓ` of the 16-bit window search (about `A / 4096` false candidates per first rise, plus
`A / (2 · 3^{k₀−1})` true periodic matches for `k₀ ≤ 6`), so a first rise costs `Θ(N²)` and
`AllPairs N B` costs `Θ(N³)`. This file checks the same `PairCond N B k₀` with the same window
search (`TwoRise.matchMask`) but with only linear-time kernel operations:

* `dOK`: the direct test at `ℓ`, as `(c mod 2^j + 2^j − (c mod 2^d) 2^ℓ) mod 2^j ≥ 2^A` with masks and
  shifts (`j = d + ℓ`, `d = B + 1 − k₀`); `dOK_sound` turns it into `TwoRise.directOK`;
* the candidates of the window search carry their exponent (found by bisection and verified);
* the first rises `k₀` with `3^{k₀} 2^N ≤ 2^{B+2} − 2^{k₀+1}` are closed by size (`smallOK`): there
  `k₀ + k₁ ≤ B` holds for every odd `n < 2^N`;
* the loop runs downwards, `c ↦ 3c mod 2^W` (an add, a shift and a mask), from a start value
  found by repeated squaring and verified (`rangeOK2`).

Soundness reuses the 2-adic lemmas of `Collatz.TwoRise` (`directOK_false`, `bit_false`,
`window_borrow`, `testBit_matchMask`, `high_bits_of_pred`).
-/

namespace CollatzConjecture.S3AnchorKernel

open Collatz.TwoRise

/-! ### Linear-time building blocks -/

/-- `2^e`, built by a shift. -/
def p2 (e : Nat) : Nat := Nat.shiftLeft 1 e

theorem p2_eq (e : Nat) : p2 e = 2 ^ e := by
  show 1 <<< e = 2 ^ e
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- `x mod 2^e`, as a mask. -/
def lo (x e : Nat) : Nat := Nat.land x (Nat.sub (p2 e) 1)

theorem lo_eq (x e : Nat) : lo x e = x % 2 ^ e := by
  unfold lo
  rw [p2_eq]
  exact Nat.and_two_pow_sub_one_eq_mod x e

/-! ### The direct test -/

/-- The direct test at `ℓ = l` for `d = B + 1 − k₀` and `cd = c mod 2^d`: with `j = d + l`, `j ≤ W`
and `(c mod 2^j + 2^j − cd · 2^l) mod 2^j ≥ 2^A`, i.e. `γ = c (1 − 2^ℓ)` has a set bit in `[A, j)`. -/
def dOK (d A W c cd l : Nat) : Bool :=
  Nat.ble (Nat.add d l) W &&
    Nat.ble (p2 A)
      (lo (Nat.sub (Nat.add (lo c (Nat.add d l)) (p2 (Nat.add d l))) (Nat.shiftLeft cd l)) (Nat.add d l))

/-- The value of the linear-time test equals the value of `directOK`. -/
theorem val_eq (c d l : Nat) :
    c * (2 ^ (d + l) + 1 - 2 ^ l) % 2 ^ (d + l) =
      (c % 2 ^ (d + l) + 2 ^ (d + l) - c % 2 ^ d * 2 ^ l) % 2 ^ (d + l) := by
  have hJ : 2 ^ (d + l) = 2 ^ d * 2 ^ l := Nat.pow_add 2 d l
  have hLJ : 2 ^ l ≤ 2 ^ (d + l) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left l d)
  have hcd : c % 2 ^ d * 2 ^ l < 2 ^ (d + l) := by
    rw [hJ]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos d)) (Nat.two_pow_pos l)
  apply nat_mod_eq_of_int_dvd
  have e1 := Nat.div_add_mod c (2 ^ (d + l))
  have e2 := Nat.div_add_mod c (2 ^ d)
  refine ⟨(c : Int) + ((c / 2 ^ (d + l) : Nat) : Int) - ((c / 2 ^ d : Nat) : Int) - 1, ?_⟩
  have i1 : ((2 ^ (d + l) * (c / 2 ^ (d + l)) + c % 2 ^ (d + l) : Nat) : Int) = (c : Int) := by
    rw [e1]
  have i2 : ((2 ^ d * (c / 2 ^ d) + c % 2 ^ d : Nat) : Int) = (c : Int) := by rw [e2]
  have i3 : ((2 ^ (d + l) : Nat) : Int) = ((2 ^ d : Nat) : Int) * ((2 ^ l : Nat) : Int) := by
    rw [hJ, Int.natCast_mul]
  push_cast at i1 i2 i3
  rw [Int.natCast_mul, Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
  push_cast
  linear_combination -i1 + (2 : Int) ^ l * i2 + ((c / 2 ^ d : Nat) : Int) * i3

/-- **The linear-time direct test implies the old one.** -/
theorem dOK_sound {d A W c l : Nat} (h : dOK d A W c (c % 2 ^ d) l = true) :
    directOK (2 ^ d) (2 ^ A) (2 ^ W) c (2 ^ l) = true := by
  unfold dOK at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨hj, hv⟩ := h
  simp only [lo_eq, p2_eq, Nat.add_eq, Nat.sub_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq] at hj hv
  rw [directOK_iff, ← Nat.pow_add]
  exact ⟨Nat.pow_le_pow_right (by decide) hj, by rw [val_eq]; exact hv⟩

/-- `dOK` at `l, l + 1, …, l + cnt − 1`. -/
def dRange (d A W c cd cnt : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih l => dOK d A W c cd l && ih (Nat.add l 1)) cnt

theorem dRange_sound {d A W c cd : Nat} : ∀ (cnt l : Nat), dRange d A W c cd cnt l = true →
    ∀ q < cnt, dOK d A W c cd (l + q) = true := by
  intro cnt
  induction cnt with
  | zero => intro l _ q hq; omega
  | succ cnt ih =>
    intro l h q hq
    have h' : (dOK d A W c cd l && dRange d A W c cd cnt (Nat.add l 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases q with _ | q
    · simpa using h'.1
    · have := ih _ h'.2 q (by omega)
      rwa [show Nat.add l 1 + q = l + (q + 1) by rw [Nat.add_eq]; omega] at this

/-! ### Candidates with their exponents -/

/-- A guess for `i` with `x = 2^i` (bisection on `[lo, hi)`, fuel `f`); only a heuristic. -/
def lg (x f : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun lo _ => lo)
    (fun _ ih lo hi => cond (Nat.ble hi (Nat.add lo 1)) lo
      (cond (Nat.beq (Nat.shiftRight x (Nat.shiftRight (Nat.add lo hi) 1)) 0)
        (ih lo (Nat.shiftRight (Nat.add lo hi) 1)) (ih (Nat.shiftRight (Nat.add lo hi) 1) hi))) f

/-- `dOK` at `ℓ = A − i` for every set bit `i` of `mm` (`i ≤ A`); fuel `f`, bisection bound `U`. -/
def fb (d A W c cd U f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun mm => Nat.beq mm 0)
    (fun _ ih mm => cond (Nat.beq mm 0) true
      (let Pt := Nat.land mm (Nat.xor mm (Nat.sub mm 1));
        let i := lg Pt 40 0 U;
        Nat.beq (p2 i) Pt && Nat.beq (Nat.land mm Pt) Pt && Nat.ble i A &&
          dOK d A W c cd (Nat.sub A i) && ih (Nat.xor mm Pt))) f

theorem fb_zero (d A W c cd U mm : Nat) : fb d A W c cd U 0 mm = Nat.beq mm 0 := rfl

theorem fb_succ (d A W c cd U f mm : Nat) : fb d A W c cd U (f + 1) mm =
    cond (Nat.beq mm 0) true
      (Nat.beq (p2 (lg (Nat.land mm (Nat.xor mm (Nat.sub mm 1))) 40 0 U))
          (Nat.land mm (Nat.xor mm (Nat.sub mm 1))) &&
        Nat.beq (Nat.land mm (Nat.land mm (Nat.xor mm (Nat.sub mm 1))))
          (Nat.land mm (Nat.xor mm (Nat.sub mm 1))) &&
        Nat.ble (lg (Nat.land mm (Nat.xor mm (Nat.sub mm 1))) 40 0 U) A &&
        dOK d A W c cd (Nat.sub A (lg (Nat.land mm (Nat.xor mm (Nat.sub mm 1))) 40 0 U)) &&
        fb d A W c cd U f (Nat.xor mm (Nat.land mm (Nat.xor mm (Nat.sub mm 1))))) := rfl

/-- Every set bit `i` of `mm` has `i ≤ A` and passed `dOK` at `ℓ = A − i`. -/
theorem fb_sound {d A W c cd U : Nat} : ∀ (f mm : Nat), fb d A W c cd U f mm = true →
    ∀ i, mm.testBit i = true → i ≤ A ∧ dOK d A W c cd (A - i) = true := by
  intro f
  induction f with
  | zero =>
    intro mm h i hi
    rw [fb_zero, Nat.beq_eq] at h
    subst h
    simp at hi
  | succ f ih =>
    intro mm h i hi
    rw [fb_succ] at h
    by_cases h0 : mm = 0
    · subst h0; simp at hi
    · have hb : Nat.beq mm 0 = false := by
        cases hq : Nat.beq mm 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) h0
      rw [hb] at h
      simp only [Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
      generalize Nat.land mm (Nat.xor mm (Nat.sub mm 1)) = Pt at h
      generalize lg Pt 40 0 U = t at h
      obtain ⟨⟨⟨⟨h1, h3⟩, hA⟩, h4⟩, h5⟩ := h
      rw [p2_eq] at h1
      subst h1
      have hmt : mm.testBit t = true := by
        have e := congrArg (fun x => Nat.testBit x t) h3
        simp only [Nat.land_eq, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at e
        exact e
      by_cases hit : i = t
      · subst hit; exact ⟨hA, by simpa [Nat.sub_eq] using h4⟩
      · apply ih _ h5 i
        rw [Nat.xor_eq, Nat.testBit_xor, hi, Nat.testBit_two_pow]
        simp [Ne.symm hit]

/-! ### The pattern test -/

/-- `TwoRise.patternCore` with the candidates checked by `fb`. -/
def patCore2 (d A W c cd E1 L M X P s : Nat) : Bool :=
  cond (Nat.blt s E1)
    (Nat.beq (Nat.land (Nat.shiftRight P s) 1) 1 && Nat.beq (Nat.mod P (Nat.pow 2 s)) 0 &&
      fb d A W c cd W L
        (Nat.land (matchMask M (Nat.sub E1 (Nat.add s 1)) (Nat.shiftRight X (Nat.add s 1))
          (Nat.shiftRight P (Nat.add s 1))) (Nat.xor M 1)))
    (Nat.beq P 0 && fb d A W c cd W L
      (Nat.land (Nat.lor (matchMask M E1 X 0) (matchMask M E1 X (Nat.sub (Nat.pow 2 E1) 1)))
        (Nat.xor M 1)))

/-- `patCore2` for `ℓ ∈ [lmin, A − 1]` with its intermediate values (masks, no divisions). -/
def patOK2 (d A W c cd E1 lmin : Nat) : Bool :=
  let L := Nat.add (Nat.sub A lmin) 1
  let P := lo (Nat.shiftRight c A) E1
  patCore2 d A W c cd E1 L (Nat.sub (p2 L) 1) (lo c (Nat.add A E1)) P (lowScan P E1 0)

theorem patCore2_zero_false {d A W c cd E1 L M X P s : Nat}
    (h : patCore2 d A W c cd E1 L M X P s = true) (hs : E1 ≤ s) :
    P = 0 ∧ fb d A W c cd W L
      (Nat.land (Nat.lor (matchMask M E1 X 0) (matchMask M E1 X (Nat.sub (Nat.pow 2 E1) 1)))
        (Nat.xor M 1)) = true := by
  have hb : Nat.blt s E1 = false := by
    rw [Bool.eq_false_iff]; intro h'; rw [Nat.blt_eq] at h'; omega
  simp only [patCore2, hb, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h
  exact h

theorem patCore2_lt {d A W c cd E1 L M X P s : Nat}
    (h : patCore2 d A W c cd E1 L M X P s = true) (hs : s < E1) :
    P.testBit s = true ∧ P % 2 ^ s = 0 ∧ fb d A W c cd W L
        (Nat.land (matchMask M (Nat.sub E1 (Nat.add s 1)) (Nat.shiftRight X (Nat.add s 1))
          (Nat.shiftRight P (Nat.add s 1))) (Nat.xor M 1)) = true := by
  have hb : Nat.blt s E1 = true := by rw [Nat.blt_eq]; exact hs
  simp only [patCore2, hb, Bool.cond_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, by rw [mod_eq', pow_eq'] at h2; exact h2, h3⟩
  rw [Nat.land_eq, shiftRight_eq', Nat.and_one_is_mod] at h1
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  simp [h1]

/-- **The pattern test.** If the window of `c` at `i ∈ [1, L − 1]` (`i ≤ A`) is `P` or `P − 1`,
`dOK` has been run and passed at `ℓ = A − i`. -/
theorem patCore2_sound {d A W c cd E1 L P s i : Nat}
    (h : patCore2 d A W c cd E1 L (2 ^ L - 1) (c % 2 ^ (A + E1)) P s = true)
    (hi1 : 1 ≤ i) (hiL : i < L) (hiA : i ≤ A)
    (hw : (c >>> i) % 2 ^ E1 = P ∨ ((c >>> i) % 2 ^ E1 + 1) % 2 ^ E1 = P) :
    dOK d A W c cd (A - i) = true := by
  have hmask : ((2 ^ L - 1) ^^^ 1).testBit i = true := testBit_xor_one_mask hi1 hiL
  have hX : ∀ j, j < E1 → (c % 2 ^ (A + E1)).testBit (i + j) = c.testBit (i + j) := by
    intro j hj
    rw [Nat.testBit_mod_two_pow]
    have : i + j < A + E1 := by omega
    simp [this]
  have hwlt : (c >>> i) % 2 ^ E1 < 2 ^ E1 := Nat.mod_lt _ (Nat.two_pow_pos _)
  rcases Nat.lt_or_ge s E1 with hs | hs
  · obtain ⟨hPs, hPs0, hf⟩ := patCore2_lt h hs
    simp only [Nat.land_eq, Nat.xor_eq, Nat.sub_eq, Nat.add_eq, shiftRight_eq'] at hf
    refine (fb_sound _ _ hf i ?_).2
    rw [Nat.testBit_and, hmask, Bool.and_true, testBit_matchMask (L := L) rfl]
    refine ⟨hiL, fun b hb => ?_⟩
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      show s + 1 + (i + b) = i + (s + 1 + b) by omega, hX _ (by omega)]
    have hb' : s + 1 + b < E1 := by omega
    rw [← testBit_window (c := c) (i := i) hb']
    rcases hw with hw | hw
    · rw [hw]
    · have hh := high_bits_of_pred hwlt hw hPs hPs0
      have e1 := congrArg (fun x => Nat.testBit x b) hh
      simp only [Nat.testBit_shiftRight] at e1
      exact e1
  · obtain ⟨hP0, hf⟩ := patCore2_zero_false h hs
    subst hP0
    simp only [Nat.land_eq, Nat.lor_eq, Nat.xor_eq, Nat.sub_eq, pow_eq'] at hf
    refine (fb_sound _ _ hf i ?_).2
    rw [Nat.testBit_and, hmask, Bool.and_true, Nat.testBit_or, Bool.or_eq_true,
      testBit_matchMask (L := L) rfl, testBit_matchMask (L := L) rfl]
    rcases hw with hw | hw
    · left
      refine ⟨hiL, fun b hb => ?_⟩
      rw [hX b hb, ← testBit_window (c := c) (i := i) hb, hw]
    · right
      refine ⟨hiL, fun b hb => ?_⟩
      have hw1 : (c >>> i) % 2 ^ E1 = 2 ^ E1 - 1 := by
        rcases Nat.lt_or_ge ((c >>> i) % 2 ^ E1 + 1) (2 ^ E1) with hh | hh
        · rw [Nat.mod_eq_of_lt hh] at hw; omega
        · omega
      rw [hX b hb, ← testBit_window (c := c) (i := i) hb, hw1]

/-! ### One first rise -/

/-- All tests for one `k₀`: `A = N − k₀` (`1` if `k₀ = N`), `d = B + 1 − k₀`, `cd = c mod 2^d`,
`y = c >>> A` and `t` (claimed) a set bit of `y`. -/
def kCore2 (B E1 W k0 c A d cd y t lmin : Nat) : Bool :=
  Nat.ble k0 (Nat.add B 1) && Nat.beq (Nat.land (Nat.shiftRight y t) 1) 1 &&
    dRange d A W c cd (Nat.add t 1) A &&
    dRange d A W c cd (Nat.sub (Nat.min A lmin) 1) 1 &&
    cond (Nat.ble A lmin) true (Nat.ble (Nat.add A E1) W && patOK2 d A W c cd E1 lmin)

/-- The size test `3^{k₀} 2^N ≤ 2^{B+2} − 2^{k₀+1}` (only tried for `k₀ ≤ 64`). -/
def smallOK (N B k0 : Nat) : Bool :=
  Nat.ble k0 64 &&
    Nat.ble (Nat.mul (Nat.pow 3 k0) (p2 N)) (Nat.sub (p2 (Nat.add B 2)) (p2 (Nat.add k0 1)))

/-- The test for one first rise `k₀` (`c = 3^{−k₀} mod 2^W`). -/
def kOK2 (N B E1 W k0 c : Nat) : Bool :=
  smallOK N B k0 ||
    (let A := cond (Nat.blt k0 N) (Nat.sub N k0) 1
     let d := Nat.sub (Nat.add B 1) k0
     let y := Nat.shiftRight c A
     kCore2 B E1 W k0 c A d (lo c d) y (lowScan y W 0)
       (Nat.max 1 (Nat.sub (Nat.add N E1) (Nat.add B 1))))

/-- **The size test is sound**: `2^ℓ 2^{B+1} + 2^{k₀} ≤ 3^{k₀} 2^N + 2^{k₀} 2^ℓ` would follow from
`k₀ + k₁ > B`, and `ℓ ≥ 1` contradicts it. -/
theorem smallOK_sound {N B k0 : Nat} (h : smallOK N B k0 = true) :
    PairCond N B k0 := by
  unfold smallOK at h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨_, h⟩ := h
  simp only [p2_eq, Nat.mul_eq, pow_eq', Nat.add_eq, Nat.sub_eq] at h
  intro a l k1 a' ha hN hl hrel
  apply Nat.le_of_not_lt
  intro hbad
  have hX : 2 ≤ 2 ^ l := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hl
    simpa using this
  have ha' : 1 ≤ a' := by
    rcases Nat.eq_zero_or_pos a' with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at hrel
      omega
    · exact h0
  have h1 : 2 ^ (l + k1) + 1 ≤ 3 ^ k0 * a + 2 ^ l := by
    have : 2 ^ (l + k1) ≤ 2 ^ (l + k1) * a' := Nat.le_mul_of_pos_right _ ha'
    omega
  have h3 : 2 ^ l * 2 ^ (B + 1) ≤ 2 ^ k0 * 2 ^ (l + k1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hQ : 1 ≤ 2 ^ k0 := Nat.one_le_two_pow
  have e2 : 2 ^ (B + 2) = 2 * 2 ^ (B + 1) := by
    rw [show B + 2 = B + 1 + 1 by omega, Nat.pow_succ]; omega
  have e3 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; omega
  rw [e2, e3] at h
  have h5 : 3 ^ k0 * (2 ^ k0 * a) ≤ 3 ^ k0 * 2 ^ N := Nat.mul_le_mul_left _ hN
  have h6 : 2 ^ k0 * (2 ^ (l + k1) + 1) ≤ 2 ^ k0 * (3 ^ k0 * a + 2 ^ l) := Nat.mul_le_mul_left _ h1
  have hpos : 1 ≤ 3 ^ k0 * 2 ^ N := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _)
  generalize 2 ^ l = X at *
  generalize 2 ^ (B + 1) = P at *
  generalize 2 ^ k0 = Q at *
  generalize 2 ^ (l + k1) = Y at *
  generalize 3 ^ k0 = R at *
  generalize 2 ^ N = M at *
  -- `X P ≤ Q Y`, `Q Y + Q ≤ R (Q a) + Q X ≤ R M + Q X`, `R M ≤ 2P − 2Q`, `X ≥ 2`, `Q ≥ 1`
  have hRM : R * M + 2 * Q ≤ 2 * P := by omega
  have hPQ : Q ≤ P := by omega
  obtain ⟨Z, rfl⟩ := Nat.exists_eq_add_of_le hPQ
  have hZ : 2 * Z ≤ X * Z := Nat.mul_le_mul_right Z hX
  nlinarith [hZ]

theorem kCore2_facts {B E1 W k0 c A d cd y t lmin : Nat}
    (h : kCore2 B E1 W k0 c A d cd y t lmin = true) :
    k0 ≤ B + 1 ∧ (y >>> t) % 2 = 1 ∧ dRange d A W c cd (t + 1) A = true ∧
      dRange d A W c cd (min A lmin - 1) 1 = true ∧
      (lmin < A → A + E1 ≤ W ∧ patOK2 d A W c cd E1 lmin = true) := by
  simp only [kCore2, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, ?_, h3, ?_, ?_⟩
  · rw [Nat.land_eq, shiftRight_eq', Nat.and_one_is_mod] at h2; exact h2
  · have : Nat.min A lmin = min A lmin := rfl
    rw [this] at h4; exact h4
  · intro hlt
    have hb : Nat.ble A lmin = false := by
      rw [Bool.eq_false_iff]; intro h'; rw [Nat.ble_eq] at h'; omega
    rw [hb, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at h5
    exact h5

/-- **Soundness of the test for one `k₀`.** -/
theorem kCore2_sound {N B E1 W k0 c A d y t lmin : Nat}
    (h : kCore2 B E1 W k0 c A d (c % 2 ^ d) y t lmin = true)
    (hA : A = cond (Nat.blt k0 N) (Nat.sub N k0) 1) (hd : d = B + 1 - k0) (hy : y = c >>> A)
    (hlmin : lmin = max 1 (N + E1 - (B + 1)))
    (hc : 3 ^ k0 * c % 2 ^ W = 1) (hcW : c < 2 ^ W) (hkN : k0 ≤ N) :
    PairCond N B k0 := by
  intro a l k1 a' ha hN hl hrel
  apply Nat.le_of_not_lt
  intro hbad
  obtain ⟨_, hbit, hdr1, hdr2, hpat⟩ := kCore2_facts h
  have haA : a < 2 ^ A := by rw [hA]; exact a_lt ha hN hkN
  have hz : c.testBit (A + t) = true := by
    have h1 : (c >>> A).testBit t = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hy]; simp [hbit]
    rwa [Nat.testBit_shiftRight] at h1
  have hbad' : B + 1 ≤ k0 + k1 := hbad
  have fin : dOK d A W c (c % 2 ^ d) l = true → False := by
    intro hq
    have := dOK_sound hq
    rw [hd] at this
    exact directOK_false this hc hrel rfl rfl rfl rfl hbad' haA
  rcases Nat.lt_or_ge (A + t) l with hlt | hge
  · exact bit_false hc hrel hcW hz (Nat.le_add_right A t) hlt haA
  rcases Nat.lt_or_ge l A with hlA | hAl
  · rcases Nat.lt_or_ge l lmin with hll | hll
    · have hq := dRange_sound _ _ hdr2 (l - 1) (by omega)
      rw [show 1 + (l - 1) = l by omega] at hq
      exact fin hq
    · obtain ⟨hAE, hp⟩ := hpat (by omega)
      have hkN' : k0 < N := by
        rcases Nat.lt_or_ge k0 N with h' | h'
        · exact h'
        · have hb : Nat.blt k0 N = false := by
            rw [Bool.eq_false_iff]; intro h''; rw [Nat.blt_eq] at h''; omega
          rw [hA, hb, Bool.cond_false] at hlA; omega
      have hAv : A = N - k0 := by
        have hb : Nat.blt k0 N = true := by rw [Nat.blt_eq]; exact hkN'
        rw [hA, hb, Bool.cond_true, Nat.sub_eq]
      have hwb := window_borrow (E := E1) hc hrel (Nat.le_of_lt hlA) hAE (by omega) haA
      simp only [patOK2, lo_eq, p2_eq, Nat.add_eq, Nat.sub_eq, shiftRight_eq'] at hp
      have hd' := patCore2_sound (A := A) (i := A - l) hp (by omega) (by omega)
        (Nat.sub_le A l) hwb
      rw [Nat.sub_sub_self (Nat.le_of_lt hlA)] at hd'
      exact fin hd'
  · have hq := dRange_sound _ _ hdr1 (l - A) (by omega)
    rw [Nat.add_sub_cancel' hAl] at hq
    exact fin hq

/-- **Soundness of `kOK2`.** -/
theorem kOK2_sound {N B E1 W k0 c : Nat} (h : kOK2 N B E1 W k0 c = true)
    (hc : 3 ^ k0 * c % 2 ^ W = 1) (hcW : c < 2 ^ W) (hkN : k0 ≤ N) : PairCond N B k0 := by
  unfold kOK2 at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact smallOK_sound h
  · have h' : kCore2 B E1 W k0 c (cond (Nat.blt k0 N) (Nat.sub N k0) 1) (Nat.sub (Nat.add B 1) k0)
        (c % 2 ^ (Nat.sub (Nat.add B 1) k0)) (Nat.shiftRight c (cond (Nat.blt k0 N) (Nat.sub N k0) 1))
        (lowScan (Nat.shiftRight c (cond (Nat.blt k0 N) (Nat.sub N k0) 1)) W 0)
        (Nat.max 1 (Nat.sub (Nat.add N E1) (Nat.add B 1))) = true := by
      rw [← lo_eq]; exact h
    exact kCore2_sound h' rfl rfl rfl rfl hc hcW hkN

/-! ### The downward loop and the chunk checker -/

/-- `k₀ = k, k − 1, …, k − cnt + 1`; on entry `c = 3^{−k} mod 2^W`; the update is `c ↦ 3c mod 2^W`. -/
def loop2 (N B E1 W cnt : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih k c => kOK2 N B E1 W k c && ih (Nat.sub k 1) (lo (Nat.add c (Nat.shiftLeft c 1)) W)) cnt

theorem loop2_succ (N B E1 W cnt k c : Nat) : loop2 N B E1 W (cnt + 1) k c =
    (kOK2 N B E1 W k c && loop2 N B E1 W cnt (Nat.sub k 1) (lo (Nat.add c (Nat.shiftLeft c 1)) W)) :=
  rfl

theorem step3 {k c W : Nat} (hc : 3 ^ k * c % 2 ^ W = 1) (hk : 1 ≤ k) :
    3 ^ (k - 1) * lo (Nat.add c (Nat.shiftLeft c 1)) W % 2 ^ W = 1 := by
  have e : Nat.add c (Nat.shiftLeft c 1) = 3 * c := by
    show c + c <<< 1 = 3 * c
    rw [Nat.shiftLeft_eq, Nat.pow_one]; omega
  have e3 : 3 ^ (k - 1) * 3 = 3 ^ k := by
    rw [← Nat.pow_succ]; congr 1; omega
  rw [lo_eq, e, Nat.mul_mod_mod, ← Nat.mul_assoc, e3, hc]

theorem loop2_sound {N B E1 W : Nat} : ∀ cnt k c,
    loop2 N B E1 W cnt k c = true → 3 ^ k * c % 2 ^ W = 1 → c < 2 ^ W → cnt ≤ k →
      RangeCond N B (k + 1 - cnt) (k + 1) := by
  intro cnt
  induction cnt with
  | zero => intro k c _ _ _ _ k0 h1 h2; omega
  | succ cnt ih =>
    intro k c h hc hcW hk k0 h1 h2 hkN
    rw [loop2_succ, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k0 k with hlt | hge
    · have hc' := step3 hc (by omega)
      have hcW' : lo (Nat.add c (Nat.shiftLeft c 1)) W < 2 ^ W := by
        rw [lo_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
      have := ih (k - 1) _ h.2 hc' hcW' (by omega)
      exact this k0 (by omega) (by omega) hkN
    · obtain rfl : k0 = k := by omega
      exact kOK2_sound h.1 hc hcW hkN

/-- The checker for `k₀ ∈ [k + 1 − cnt, k]` (`cnt ≤ k`): `c₀ < 2^W` and `3^k c₀ ≡ 1 (mod 2^W)`, then
the downward loop. -/
def rangeOK2 (N B E1 W k cnt c0 : Nat) : Bool :=
  Nat.ble cnt k && Nat.blt c0 (p2 W) && Nat.beq (lo (Nat.mul (Nat.pow 3 k) c0) W) 1 &&
    loop2 N B E1 W cnt k c0

/-- **Soundness of the chunk checker.** -/
theorem rangeOK2_sound {N B E1 W k cnt c0 : Nat} (h : rangeOK2 N B E1 W k cnt c0 = true) :
    RangeCond N B (k + 1 - cnt) (k + 1) := by
  unfold rangeOK2 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, lo_eq, p2_eq, Nat.mul_eq,
    pow_eq'] at h
  obtain ⟨⟨⟨hk, hW⟩, hc⟩, hl⟩ := h
  exact loop2_sound cnt k c0 hl hc hW hk

/-- `acc · b^e mod 2^W` by repeated squaring with fuel `f` (only produces a start value;
`rangeOK2` verifies it). -/
def powLo (W : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc => cond (Nat.beq e 0) acc
      (powLo W f (lo (Nat.mul b b) W) (Nat.shiftRight e 1)
        (cond (Nat.beq (Nat.land e 1) 1) (lo (Nat.mul acc b) W) acc))

end CollatzConjecture.S3AnchorKernel

#print axioms CollatzConjecture.S3AnchorKernel.rangeOK2_sound

/-
C1 import-only integration notice. C4's exact Alick/Marshall Check2/3
port is retained below, with only imports redirected to the identical
original Collatz.TwoRiseCheck already used by this workspace's Run adapter.
Original Apache-2.0 license and all author credits are retained. No
mathematical declaration or proof body is changed.
-/
/-
LOCAL CHANGE NOTICE (Apache-2.0, section 4(b))
Vendored Alick/Marshall checker: Collatz/TwoRiseCheck3.lean
https://github.com/LeeMarshall1113/collatz-m-cycles, commit
4c5dfafd793e408578ef41d1608aee876587e40d (Apache-2.0).
Local changes: import redirect to unchanged locally vendored checker,
this notice, and diagnostic commands. Mathematical declarations and proof
bodies are unchanged. Original bytes and hash retained in kernel-plan.
-/


/-!
# `TwoRise2` with an adaptive window (heavy first rises)

In `TwoRise2.kOK2` the window search matches only the bits of `P = (c >>> A) mod 2^{E₁}` above its
lowest set bit `s` (the borrow ambiguity). When `s` is close to `E₁` almost nothing is matched, and
the search returns about `A / 2^{E₁ − s − 1}` candidates, each followed by a direct test. At
`N = 384012` a single such first rise (`s ≥ E₁ − 3`, probability about `2⁻²⁰` per rise) produced
tens of thousands of candidates in one declaration and took a module to 13 GB.

`kOK2x` therefore looks at `P` first: if its low `E₁ − D` bits vanish (`s ≥ E₁ − D`) it runs
`kOK2` with the wider window `E₂`, otherwise with `E₁`. Both branches are `kOK2`, so soundness is
`kOK2_sound` in each case; the loop and the chunk checker are those of `TwoRise2` with `kOK2x`.
-/

namespace CollatzConjecture.S3AnchorKernel

open Collatz.TwoRise

/-- `kOK2` with window `E₂` when the low `E₁ − D` bits of the window at `A` vanish, else `E₁`. -/
def kOK2x (N B E1 E2 D W k0 c : Nat) : Bool :=
  cond (Nat.beq (lo (Nat.shiftRight c (cond (Nat.blt k0 N) (Nat.sub N k0) 1)) (Nat.sub E1 D)) 0)
    (kOK2 N B E2 W k0 c) (kOK2 N B E1 W k0 c)

theorem kOK2x_sound {N B E1 E2 D W k0 c : Nat} (h : kOK2x N B E1 E2 D W k0 c = true)
    (hc : 3 ^ k0 * c % 2 ^ W = 1) (hcW : c < 2 ^ W) (hkN : k0 ≤ N) : PairCond N B k0 := by
  unfold kOK2x at h
  cases hb : Nat.beq (lo (Nat.shiftRight c (cond (Nat.blt k0 N) (Nat.sub N k0) 1)) (Nat.sub E1 D)) 0
  · rw [hb, Bool.cond_false] at h; exact kOK2_sound h hc hcW hkN
  · rw [hb, Bool.cond_true] at h; exact kOK2_sound h hc hcW hkN

/-- `loop2` with `kOK2x`. -/
def loop2x (N B E1 E2 D W cnt : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih k c => kOK2x N B E1 E2 D W k c &&
      ih (Nat.sub k 1) (lo (Nat.add c (Nat.shiftLeft c 1)) W)) cnt

theorem loop2x_succ (N B E1 E2 D W cnt k c : Nat) : loop2x N B E1 E2 D W (cnt + 1) k c =
    (kOK2x N B E1 E2 D W k c &&
      loop2x N B E1 E2 D W cnt (Nat.sub k 1) (lo (Nat.add c (Nat.shiftLeft c 1)) W)) := rfl

theorem loop2x_sound {N B E1 E2 D W : Nat} : ∀ cnt k c,
    loop2x N B E1 E2 D W cnt k c = true → 3 ^ k * c % 2 ^ W = 1 → c < 2 ^ W → cnt ≤ k →
      RangeCond N B (k + 1 - cnt) (k + 1) := by
  intro cnt
  induction cnt with
  | zero => intro k c _ _ _ _ k0 h1 h2; omega
  | succ cnt ih =>
    intro k c h hc hcW hk k0 h1 h2 hkN
    rw [loop2x_succ, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k0 k with hlt | hge
    · have hc' := step3 hc (by omega)
      have hcW' : lo (Nat.add c (Nat.shiftLeft c 1)) W < 2 ^ W := by
        rw [lo_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
      have := ih (k - 1) _ h.2 hc' hcW' (by omega)
      exact this k0 (by omega) (by omega) hkN
    · obtain rfl : k0 = k := by omega
      exact kOK2x_sound h.1 hc hcW hkN

/-- `rangeOK2` with `kOK2x`. -/
def rangeOK2x (N B E1 E2 D W k cnt c0 : Nat) : Bool :=
  Nat.ble cnt k && Nat.blt c0 (p2 W) && Nat.beq (lo (Nat.mul (Nat.pow 3 k) c0) W) 1 &&
    loop2x N B E1 E2 D W cnt k c0

theorem rangeOK2x_sound {N B E1 E2 D W k cnt c0 : Nat}
    (h : rangeOK2x N B E1 E2 D W k cnt c0 = true) : RangeCond N B (k + 1 - cnt) (k + 1) := by
  unfold rangeOK2x at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, lo_eq, p2_eq, Nat.mul_eq,
    pow_eq'] at h
  obtain ⟨⟨⟨hk, hW⟩, hc⟩, hl⟩ := h
  exact loop2x_sound cnt k c0 hl hc hW hk

end CollatzConjecture.S3AnchorKernel

#print axioms CollatzConjecture.S3AnchorKernel.rangeOK2x_sound

/-! The material above is the unchanged Alick/Marshall evaluator and C4's
No finite row is claimed until every required evaluated block is proved.
-/
namespace CollatzConjecture.S3AnchorEvaluator

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorBlocks
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Verified repeated squaring. The fuel bound is checked by the client;
the modulus prevents any need to construct the full input power. -/
theorem powLo_correct (W f b e acc : ℕ) (he : e<2^f) (ha : acc<2^W) :
    powLo W f b e acc=(acc*b^e)%2^W := by
  induction f generalizing b e acc with
  | zero =>
    have he0 : e=0 := by simpa using he
    subst e
    simp [powLo,Nat.mod_eq_of_lt ha]
  | succ f ih =>
    by_cases he0 : e=0
    · subst e;simpa only [powLo,Nat.beq_refl,Bool.cond_true,pow_zero,mul_one] using (Nat.mod_eq_of_lt ha).symm
    have hb0 : Nat.beq e 0=false := by
      cases hb : Nat.beq e 0
      · rfl
      · exact False.elim (he0 (Nat.eq_of_beq_eq_true hb))
    have he2 : e/2<2^f := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<(2:ℕ))).2
      simpa [pow_succ,Nat.mul_comm] using he
    have heq:=Nat.mod_add_div e 2
    have hbit : Nat.land e 1=e%2 := by rw [Nat.land_eq,Nat.and_one_is_mod]
    simp only [powLo,hb0,Bool.cond_false,shiftRight_eq',Nat.mul_eq,Nat.shiftRight_eq_div_pow,pow_one]
    rcases Nat.mod_two_eq_zero_or_one e with hp | hp
    · have hb : Nat.beq (Nat.land e 1) 1=false := by rw [hbit,hp];rfl
      rw [hb,Bool.cond_false,ih _ _ _ he2 ha]
      have hpow : (b*b)^(e/2)=b^e := by
        calc
          _=(b^2)^(e/2) := by congr 1;ring
          _=b^(2*(e/2)) := by rw [pow_mul]
          _=b^e := by congr 1;omega
      calc
        _=(acc*(b*b)^(e/2))%2^W := by
          simp only [lo_eq,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]
        _=_ := by rw [hpow]
    · have hb : Nat.beq (Nat.land e 1) 1=true := by rw [hbit,hp];rfl
      rw [hb,Bool.cond_true,ih _ _ _ he2 (by rw [lo_eq];exact Nat.mod_lt _ (Nat.two_pow_pos _))]
      have hpow : b*(b*b)^(e/2)=b^e := by
        calc
          _=b^(2*(e/2)+1) := by rw [pow_add,pow_mul];ring
          _=b^e := by congr 1;omega
      calc
        _=((acc*b)*(b*b)^(e/2))%2^W := by
          simp only [lo_eq,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]
        _=_ := by rw [mul_assoc,hpow]

theorem jump_inverse {a s c W : ℕ} (hs : s≤a)
    (hc : 3^a*c%2^W=1) :
    3^(a-s)*lo (3^s*c) W%2^W=1 := by
  rw [lo_eq,Nat.mul_mod_mod,←Nat.mul_assoc,←pow_add]
  simpa only [Nat.sub_add_cancel hs] using hc

def anchorLoop (N B E1 E2 D W s mult cnt : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive:=fun _=>ℕ→ℕ→Bool) (fun _ _=>true)
    (fun _ ih a c=>kOK2x N B E1 E2 D W a c &&
      ih (Nat.sub a s) (lo (Nat.mul mult c) W)) cnt

theorem anchorLoop_succ (N B E1 E2 D W s mult cnt a c : ℕ) :
    anchorLoop N B E1 E2 D W s mult (cnt+1) a c =
    (kOK2x N B E1 E2 D W a c &&
      anchorLoop N B E1 E2 D W s mult cnt (a-s) (lo (mult*c) W)) := rfl

theorem anchorLoop_sound {N B E1 E2 D W s mult : ℕ} (hm : mult=3^s) :
    ∀ cnt a c, (cnt-1)*s≤a → a≤N → 3^a*c%2^W=1 → c<2^W →
    anchorLoop N B E1 E2 D W s mult cnt a c=true →
    ∀ r, r<cnt → PairCond N B (a-r*s) := by
  intro cnt
  induction cnt with
  | zero => intro a c hsize ha hc hcW h r hr;omega
  | succ cnt ih =>
    intro a c hsize ha hc hcW h r hr
    rw [anchorLoop_succ,Bool.and_eq_true] at h
    cases r with
    | zero => simpa using kOK2x_sound h.1 hc hcW ha
    | succ r =>
      have hcnt : 0<cnt := by omega
      have hs : s≤a := (Nat.le_mul_of_pos_left s hcnt).trans (by simpa using hsize)
      have hinv := jump_inverse hs hc
      have hlim : lo (mult*c) W<2^W := by
        rw [lo_eq];exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hsize' : (cnt-1)*s≤a-s := by
        have heq : (cnt-1)*s+s=cnt*s := by rw [←Nat.succ_mul];congr 1;omega
        simp only [Nat.succ_sub_one] at hsize
        omega
      have hrec:=ih (a-s) (lo (mult*c) W) hsize' (by omega)
        (by simpa only [hm] using hinv) hlim h.2 r (by omega)
      simpa only [Nat.sub_sub,Nat.succ_mul,Nat.add_comm] using hrec

def anchorCheck (N B E1 E2 D W s a cnt c : ℕ) : Bool :=
  Nat.blt 0 W && Nat.blt a (p2 64) &&
  Nat.ble ((cnt-1)*s) a && Nat.ble a N && Nat.blt c (p2 W) &&
    Nat.beq (lo (Nat.mul (powLo W 64 3 a 1) c) W) 1 &&
    anchorLoop N B E1 E2 D W s (Nat.pow 3 s) cnt a c

theorem anchorCheck_sound {N B E1 E2 D W s a cnt c : ℕ}
    (h : anchorCheck N B E1 E2 D W s a cnt c=true) :
    ∀ r, r<cnt → PairCond N B (a-r*s) := by
  unfold anchorCheck at h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,lo_eq,p2_eq,
    Nat.mul_eq,pow_eq'] at h
  obtain ⟨⟨⟨⟨⟨⟨hW,hfuel⟩,hsize⟩,ha⟩,hcW⟩,hc⟩,hl⟩:=h
  have hpos : 1<(2:ℕ)^W := by
    simpa using Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hW
  rw [powLo_correct W 64 3 a 1 hfuel hpos,one_mul,Nat.mod_mul_mod] at hc
  exact anchorLoop_sound rfl cnt a c hsize ha hc hcW hl

end CollatzConjecture.S3AnchorEvaluator

#print axioms CollatzConjecture.S3AnchorEvaluator.jump_inverse
#print axioms CollatzConjecture.S3AnchorEvaluator.powLo_correct
#print axioms CollatzConjecture.S3AnchorEvaluator.anchorLoop_sound
#print axioms CollatzConjecture.S3AnchorEvaluator.anchorCheck_sound

namespace CollatzConjecture.S3AnchorAssembly
open Collatz.TwoRise S3AnchorBlocks S3AnchorEvaluator
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- Turn a checked spaced-anchor chunk into an ordinary full interval. -/
theorem checked_range {N B top h σ E1 E2 D W cnt c : ℕ}
    (hc : anchorCheck (N+σ) (B-h) E1 E2 D W (h+1) top cnt c=true)
    (hcnt : 0<cnt) (hsize : (cnt-1)*(h+1)≤top)
    (hσ : 3*h≤5*σ) (hhB : h≤B) :
    RangeCond N B (top+h+1-cnt*(h+1)) (top+h+1) :=
  range_of_anchors hcnt hsize hσ hhB (anchorCheck_sound hc)

/-- Combine the symbolic prefix and a checked suffix. -/
theorem allPairs_of_suffix {N K M σ : ℕ}
    (hp : 3*M≤5*σ) (hk : M+σ≤K)
    (hr : RangeCond N (N+K) (M+1) (N+1)) : AllPairs N (N+K) := by
  intro a ha haN
  by_cases ham : a≤M
  · exact prefix_sound hp hk ham
  · exact hr a (by omega) (by omega) haN

end CollatzConjecture.S3AnchorAssembly
#print axioms CollatzConjecture.S3AnchorAssembly.checked_range
#print axioms CollatzConjecture.S3AnchorAssembly.allPairs_of_suffix


/- The actual-Run adapter is the existing MarshallTwoRiseActual algebra,
with original Alick/Marshall, C4, Run and physical-source credits retained.
It adds no assumptions about the odd cofactors, falls, or cycle type. -/
namespace CollatzConjecture.S3AnchorActualClient
open Collatz.TwoRise ThreeRiseArithmetic
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem universal {N B a b e f x y z : ℕ} (h : AllPairs N B)
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hx : x+1≤2^N) : a+b≤B := by
  obtain ⟨t,_,hto,hxt,hyt⟩:=run_quotient r1
  obtain ⟨v,_,_,hyv,_⟩:=run_quotient r2
  have hr : 3^a*t+2^e=2^(e+b)*v+1 := by
    calc
      _=2^e*(y+1)+1 := by nlinarith
      _=2^e*(2^b*v)+1 := by rw [hyv]
      _=_ := by rw [pow_add];ring
  exact h a r1.apos (run_source_bound r1 hx) t e b v hto
    (by simpa only [←hxt] using hx) r1.epos hr

end CollatzConjecture.S3AnchorActualClient
#print axioms CollatzConjecture.S3AnchorActualClient.universal


set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3AnchorRow28370425

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorAssembly S3AnchorBlocks S3AnchorEvaluator

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

theorem c0 : anchorCheck 28610425 28679687 26 58 8 2149392 400001 27970425 2 (powLo 2149392 64 ((p2 (2149392+1)+1)/3) 27970425 1)=true := by decide +kernel

theorem r0 : RangeCond 28370425 29079687 27570424 28370426 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=27970425) (h:=400000) (σ:=240000) (cnt:=2) (W:=2149392) c0 (by decide) (by decide) (by decide) (by decide)

theorem c1 : anchorCheck 28610425 28679687 26 58 8 3749396 400001 27170423 2 (powLo 3749396 64 ((p2 (3749396+1)+1)/3) 27170423 1)=true := by decide +kernel

theorem r1 : RangeCond 28370425 29079687 26770422 27570424 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=27170423) (h:=400000) (σ:=240000) (cnt:=2) (W:=3749396) c1 (by decide) (by decide) (by decide) (by decide)

theorem c2 : anchorCheck 28610425 28679687 26 58 8 5349400 400001 26370421 2 (powLo 5349400 64 ((p2 (5349400+1)+1)/3) 26370421 1)=true := by decide +kernel

theorem r2 : RangeCond 28370425 29079687 25970420 26770422 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=26370421) (h:=400000) (σ:=240000) (cnt:=2) (W:=5349400) c2 (by decide) (by decide) (by decide) (by decide)

theorem c3 : anchorCheck 28610425 28679687 26 58 8 6949404 400001 25570419 2 (powLo 6949404 64 ((p2 (6949404+1)+1)/3) 25570419 1)=true := by decide +kernel

theorem r3 : RangeCond 28370425 29079687 25170418 25970420 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=25570419) (h:=400000) (σ:=240000) (cnt:=2) (W:=6949404) c3 (by decide) (by decide) (by decide) (by decide)

theorem c4 : anchorCheck 28610425 28679687 26 58 8 8549408 400001 24770417 2 (powLo 8549408 64 ((p2 (8549408+1)+1)/3) 24770417 1)=true := by decide +kernel

theorem r4 : RangeCond 28370425 29079687 24370416 25170418 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=24770417) (h:=400000) (σ:=240000) (cnt:=2) (W:=8549408) c4 (by decide) (by decide) (by decide) (by decide)

theorem c5 : anchorCheck 28610425 28679687 26 58 8 10149412 400001 23970415 2 (powLo 10149412 64 ((p2 (10149412+1)+1)/3) 23970415 1)=true := by decide +kernel

theorem r5 : RangeCond 28370425 29079687 23570414 24370416 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=23970415) (h:=400000) (σ:=240000) (cnt:=2) (W:=10149412) c5 (by decide) (by decide) (by decide) (by decide)

theorem c6 : anchorCheck 28610425 28679687 26 58 8 11749416 400001 23170413 2 (powLo 11749416 64 ((p2 (11749416+1)+1)/3) 23170413 1)=true := by decide +kernel

theorem r6 : RangeCond 28370425 29079687 22770412 23570414 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=23170413) (h:=400000) (σ:=240000) (cnt:=2) (W:=11749416) c6 (by decide) (by decide) (by decide) (by decide)

theorem c7 : anchorCheck 28610425 28679687 26 58 8 13349420 400001 22370411 2 (powLo 13349420 64 ((p2 (13349420+1)+1)/3) 22370411 1)=true := by decide +kernel

theorem r7 : RangeCond 28370425 29079687 21970410 22770412 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=22370411) (h:=400000) (σ:=240000) (cnt:=2) (W:=13349420) c7 (by decide) (by decide) (by decide) (by decide)

theorem c8 : anchorCheck 28610425 28679687 26 58 8 14949424 400001 21570409 2 (powLo 14949424 64 ((p2 (14949424+1)+1)/3) 21570409 1)=true := by decide +kernel

theorem r8 : RangeCond 28370425 29079687 21170408 21970410 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=21570409) (h:=400000) (σ:=240000) (cnt:=2) (W:=14949424) c8 (by decide) (by decide) (by decide) (by decide)

theorem c9 : anchorCheck 28610425 28679687 26 58 8 16549428 400001 20770407 2 (powLo 16549428 64 ((p2 (16549428+1)+1)/3) 20770407 1)=true := by decide +kernel

theorem r9 : RangeCond 28370425 29079687 20370406 21170408 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=20770407) (h:=400000) (σ:=240000) (cnt:=2) (W:=16549428) c9 (by decide) (by decide) (by decide) (by decide)

theorem c10 : anchorCheck 28610425 28679687 26 58 8 18149432 400001 19970405 2 (powLo 18149432 64 ((p2 (18149432+1)+1)/3) 19970405 1)=true := by decide +kernel

theorem r10 : RangeCond 28370425 29079687 19570404 20370406 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=19970405) (h:=400000) (σ:=240000) (cnt:=2) (W:=18149432) c10 (by decide) (by decide) (by decide) (by decide)

theorem c11 : anchorCheck 28610425 28679687 26 58 8 19749436 400001 19170403 2 (powLo 19749436 64 ((p2 (19749436+1)+1)/3) 19170403 1)=true := by decide +kernel

theorem r11 : RangeCond 28370425 29079687 18770402 19570404 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=19170403) (h:=400000) (σ:=240000) (cnt:=2) (W:=19749436) c11 (by decide) (by decide) (by decide) (by decide)

theorem c12 : anchorCheck 28610425 28679687 26 58 8 21349440 400001 18370401 2 (powLo 21349440 64 ((p2 (21349440+1)+1)/3) 18370401 1)=true := by decide +kernel

theorem r12 : RangeCond 28370425 29079687 17970400 18770402 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=18370401) (h:=400000) (σ:=240000) (cnt:=2) (W:=21349440) c12 (by decide) (by decide) (by decide) (by decide)

theorem c13 : anchorCheck 28610425 28679687 26 58 8 22949444 400001 17570399 2 (powLo 22949444 64 ((p2 (22949444+1)+1)/3) 17570399 1)=true := by decide +kernel

theorem r13 : RangeCond 28370425 29079687 17170398 17970400 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=17570399) (h:=400000) (σ:=240000) (cnt:=2) (W:=22949444) c13 (by decide) (by decide) (by decide) (by decide)

theorem c14 : anchorCheck 28610425 28679687 26 58 8 24549448 400001 16770397 2 (powLo 24549448 64 ((p2 (24549448+1)+1)/3) 16770397 1)=true := by decide +kernel

theorem r14 : RangeCond 28370425 29079687 16370396 17170398 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=16770397) (h:=400000) (σ:=240000) (cnt:=2) (W:=24549448) c14 (by decide) (by decide) (by decide) (by decide)

theorem c15 : anchorCheck 28610425 28679687 26 58 8 26149452 400001 15970395 2 (powLo 26149452 64 ((p2 (26149452+1)+1)/3) 15970395 1)=true := by decide +kernel

theorem r15 : RangeCond 28370425 29079687 15570394 16370396 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=15970395) (h:=400000) (σ:=240000) (cnt:=2) (W:=26149452) c15 (by decide) (by decide) (by decide) (by decide)

theorem c16 : anchorCheck 28610425 28679687 26 58 8 27749456 400001 15170393 2 (powLo 27749456 64 ((p2 (27749456+1)+1)/3) 15170393 1)=true := by decide +kernel

theorem r16 : RangeCond 28370425 29079687 14770392 15570394 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=15170393) (h:=400000) (σ:=240000) (cnt:=2) (W:=27749456) c16 (by decide) (by decide) (by decide) (by decide)

theorem c17 : anchorCheck 28610425 28679687 26 58 8 29349460 400001 14370391 2 (powLo 29349460 64 ((p2 (29349460+1)+1)/3) 14370391 1)=true := by decide +kernel

theorem r17 : RangeCond 28370425 29079687 13970390 14770392 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=14370391) (h:=400000) (σ:=240000) (cnt:=2) (W:=29349460) c17 (by decide) (by decide) (by decide) (by decide)

theorem c18 : anchorCheck 28610425 28679687 26 58 8 30949464 400001 13570389 2 (powLo 30949464 64 ((p2 (30949464+1)+1)/3) 13570389 1)=true := by decide +kernel

theorem r18 : RangeCond 28370425 29079687 13170388 13970390 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=13570389) (h:=400000) (σ:=240000) (cnt:=2) (W:=30949464) c18 (by decide) (by decide) (by decide) (by decide)

theorem c19 : anchorCheck 28610425 28679687 26 58 8 32549468 400001 12770387 2 (powLo 32549468 64 ((p2 (32549468+1)+1)/3) 12770387 1)=true := by decide +kernel

theorem r19 : RangeCond 28370425 29079687 12370386 13170388 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=12770387) (h:=400000) (σ:=240000) (cnt:=2) (W:=32549468) c19 (by decide) (by decide) (by decide) (by decide)

theorem c20 : anchorCheck 28610425 28679687 26 58 8 34149472 400001 11970385 2 (powLo 34149472 64 ((p2 (34149472+1)+1)/3) 11970385 1)=true := by decide +kernel

theorem r20 : RangeCond 28370425 29079687 11570384 12370386 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=11970385) (h:=400000) (σ:=240000) (cnt:=2) (W:=34149472) c20 (by decide) (by decide) (by decide) (by decide)

theorem c21 : anchorCheck 28610425 28679687 26 58 8 35749476 400001 11170383 2 (powLo 35749476 64 ((p2 (35749476+1)+1)/3) 11170383 1)=true := by decide +kernel

theorem r21 : RangeCond 28370425 29079687 10770382 11570384 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=11170383) (h:=400000) (σ:=240000) (cnt:=2) (W:=35749476) c21 (by decide) (by decide) (by decide) (by decide)

theorem c22 : anchorCheck 28610425 28679687 26 58 8 37349480 400001 10370381 2 (powLo 37349480 64 ((p2 (37349480+1)+1)/3) 10370381 1)=true := by decide +kernel

theorem r22 : RangeCond 28370425 29079687 9970380 10770382 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=10370381) (h:=400000) (σ:=240000) (cnt:=2) (W:=37349480) c22 (by decide) (by decide) (by decide) (by decide)

theorem c23 : anchorCheck 28610425 28679687 26 58 8 38949484 400001 9570379 2 (powLo 38949484 64 ((p2 (38949484+1)+1)/3) 9570379 1)=true := by decide +kernel

theorem r23 : RangeCond 28370425 29079687 9170378 9970380 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=9570379) (h:=400000) (σ:=240000) (cnt:=2) (W:=38949484) c23 (by decide) (by decide) (by decide) (by decide)

theorem c24 : anchorCheck 28610425 28679687 26 58 8 40549488 400001 8770377 2 (powLo 40549488 64 ((p2 (40549488+1)+1)/3) 8770377 1)=true := by decide +kernel

theorem r24 : RangeCond 28370425 29079687 8370376 9170378 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=8770377) (h:=400000) (σ:=240000) (cnt:=2) (W:=40549488) c24 (by decide) (by decide) (by decide) (by decide)

theorem c25 : anchorCheck 28610425 28679687 26 58 8 42149492 400001 7970375 2 (powLo 42149492 64 ((p2 (42149492+1)+1)/3) 7970375 1)=true := by decide +kernel

theorem r25 : RangeCond 28370425 29079687 7570374 8370376 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=7970375) (h:=400000) (σ:=240000) (cnt:=2) (W:=42149492) c25 (by decide) (by decide) (by decide) (by decide)

theorem c26 : anchorCheck 28610425 28679687 26 58 8 43749496 400001 7170373 2 (powLo 43749496 64 ((p2 (43749496+1)+1)/3) 7170373 1)=true := by decide +kernel

theorem r26 : RangeCond 28370425 29079687 6770372 7570374 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=7170373) (h:=400000) (σ:=240000) (cnt:=2) (W:=43749496) c26 (by decide) (by decide) (by decide) (by decide)

theorem c27 : anchorCheck 28610425 28679687 26 58 8 45349500 400001 6370371 2 (powLo 45349500 64 ((p2 (45349500+1)+1)/3) 6370371 1)=true := by decide +kernel

theorem r27 : RangeCond 28370425 29079687 5970370 6770372 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=6370371) (h:=400000) (σ:=240000) (cnt:=2) (W:=45349500) c27 (by decide) (by decide) (by decide) (by decide)

theorem c28 : anchorCheck 28610425 28679687 26 58 8 46949504 400001 5570369 2 (powLo 46949504 64 ((p2 (46949504+1)+1)/3) 5570369 1)=true := by decide +kernel

theorem r28 : RangeCond 28370425 29079687 5170368 5970370 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=5570369) (h:=400000) (σ:=240000) (cnt:=2) (W:=46949504) c28 (by decide) (by decide) (by decide) (by decide)

theorem c29 : anchorCheck 28610425 28679687 26 58 8 48549508 400001 4770367 2 (powLo 48549508 64 ((p2 (48549508+1)+1)/3) 4770367 1)=true := by decide +kernel

theorem r29 : RangeCond 28370425 29079687 4370366 5170368 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=4770367) (h:=400000) (σ:=240000) (cnt:=2) (W:=48549508) c29 (by decide) (by decide) (by decide) (by decide)

theorem c30 : anchorCheck 28610425 28679687 26 58 8 50149512 400001 3970365 2 (powLo 50149512 64 ((p2 (50149512+1)+1)/3) 3970365 1)=true := by decide +kernel

theorem r30 : RangeCond 28370425 29079687 3570364 4370366 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=3970365) (h:=400000) (σ:=240000) (cnt:=2) (W:=50149512) c30 (by decide) (by decide) (by decide) (by decide)

theorem c31 : anchorCheck 28610425 28679687 26 58 8 51749516 400001 3170363 2 (powLo 51749516 64 ((p2 (51749516+1)+1)/3) 3170363 1)=true := by decide +kernel

theorem r31 : RangeCond 28370425 29079687 2770362 3570364 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=3170363) (h:=400000) (σ:=240000) (cnt:=2) (W:=51749516) c31 (by decide) (by decide) (by decide) (by decide)

theorem c32 : anchorCheck 28610425 28679687 26 58 8 53349520 400001 2370361 2 (powLo 53349520 64 ((p2 (53349520+1)+1)/3) 2370361 1)=true := by decide +kernel

theorem r32 : RangeCond 28370425 29079687 1970360 2770362 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=2370361) (h:=400000) (σ:=240000) (cnt:=2) (W:=53349520) c32 (by decide) (by decide) (by decide) (by decide)

theorem c33 : anchorCheck 28610425 28679687 26 58 8 54949524 400001 1570359 2 (powLo 54949524 64 ((p2 (54949524+1)+1)/3) 1570359 1)=true := by decide +kernel

theorem r33 : RangeCond 28370425 29079687 1170358 1970360 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=1570359) (h:=400000) (σ:=240000) (cnt:=2) (W:=54949524) c33 (by decide) (by decide) (by decide) (by decide)

theorem c34 : anchorCheck 28610425 28679687 26 58 8 56549528 400001 770357 2 (powLo 56549528 64 ((p2 (56549528+1)+1)/3) 770357 1)=true := by decide +kernel

theorem r34 : RangeCond 28370425 29079687 370356 1170358 := by

  exact checked_range (N:=28370425) (B:=29079687) (top:=770357) (h:=400000) (σ:=240000) (cnt:=2) (W:=56549528) c34 (by decide) (by decide) (by decide) (by decide)

theorem suffix : RangeCond 28370425 29079687 370356 28370426 := (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans r34 r33) r32) r31) r30) r29) r28) r27) r26) r25) r24) r23) r22) r21) r20) r19) r18) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1) r0)

theorem allPairs : AllPairs 28370425 29079687 := by

  apply allPairs_of_suffix (N:=28370425) (K:=709262) (M:=443288) (σ:=265973) (by decide) (by decide)

  intro a ha hb haN

  exact suffix a (by omega) hb haN

end CollatzConjecture.S3AnchorRow28370425

#print axioms CollatzConjecture.S3AnchorRow28370425.allPairs

namespace CollatzConjecture.S3AnchorCertificate
open ThreeRiseArithmetic
set_option autoImplicit false
theorem row28370425 {a b e f x y z : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hx : x+1≤2^28370425) : a+b≤29079687 :=
  S3AnchorActualClient.universal S3AnchorRow28370425.allPairs r1 r2 hx
end CollatzConjecture.S3AnchorCertificate
#print axioms CollatzConjecture.S3AnchorCertificate.row28370425
