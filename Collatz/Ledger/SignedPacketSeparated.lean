import Collatz.Ledger.SignedPacketSwitch

/-!
# Both isolated packet digits at arbitrary positions

At the boundaries x = 2*v-5, digit 0 has shortcuts 110 and digit 1
has 101.  They obey 8*v' = 9*v+b.  The input hypotheses below only
refer to the original packet stream, grouped into finite pieces.
No hypotheses about an orbit of a comparison are needed.
-/

namespace CollatzConjecture.SignedPacketSeparated

open SignedPacketSwitch Function

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

/-- A run can be read by switching, then staying.  An isolated
packet may be combined with part of the next long run. -/
inductive Piece
  | zero | one | up | down | shortOne | shortZero
  deriving DecidableEq

open Piece

def before : Piece → Bool
  | zero | up | shortOne => false
  | one | down | shortZero => true

def after : Piece → Bool
  | zero | down | shortOne => false
  | one | up | shortZero => true

def len : Piece → ℕ
  | zero | one => 1
  | up => 12
  | down | shortOne => 11
  | shortZero => 13

def bias : Piece → ℕ
  | zero | down => 0
  | one => 1
  | up => 9^12 - 8^12
  | shortOne => 9^10
  | shortZero => 8*(9^12 - 8^12)

/-- The input words in order are 0, 1, twelve ones, eleven
zeros, 1 and ten zeros, 0 and twelve ones. -/
def Reads (c : Piece) (v w : ℕ) : Prop :=
  8^len c * w = 9^len c * v + bias c

def Tail (b : Bool) (x : ℕ) : Prop :=
  ∃ (c : ℕ → Piece) (v : ℕ → ℕ), v 0 = x ∧ before (c 0) = b ∧
    ∀ i, Reads (c i) (v i) (v (i+1)) ∧ after (c i) = before (c (i+1))

def First (b : Bool) : Piece := if b then up else shortOne

/-- A long first one-run or an isolated one with a long zero run. -/
def Opening (b : Bool) (x : ℕ) : Prop :=
  ∃ z, Reads (First b) x z ∧ Tail b z

abbrev A₀ : ℕ := 26351893475
abbrev B₀ : ℕ := 28780489241

def coeff (s : Bool) := if s then B₀ else A₀

def phase (s b : Bool) : Chart :=
  let q := if b then 3^20 else 3^18
  ⟨coeff s, q, 10*q, if b then coeff s else 0⟩

def residue (s : Bool) : Piece → ℕ
  | zero | one => 6
  | up => if s then 26359307685 else 8119480363
  | down => if s then 4706685439 else 52272681
  | shortOne => if s then 3883249133 else 8537661891
  | shortZero => if s then 420475322871 else 350284251985

def step (s : Bool) (c : Piece) : Edge :=
  ⟨phase s (before c), phase s (after c), 8^len c, 9^len c,
    bias c, 3*len c, residue s c⟩

theorem step_valid (s : Bool) (c : Piece) : (step s c).valid := by
  cases s <;> cases c <;> decide +kernel

private theorem rises {c : Piece} {x y : ℕ} (hr : Reads c x y) (hx : 0 < x) :
    x < y := by
  have h : (8:ℕ)^len c < 9^len c := by cases c <;> decide
  have hh := Nat.mul_lt_mul_of_pos_right h hx
  have h' : 8^len c*x < 8^len c*y := by
    rw [show 8^len c*y = 9^len c*x + bias c from hr]
    exact lt_of_lt_of_le hh (Nat.le_add_right _ _)
  exact Nat.lt_of_mul_lt_mul_left h'

private theorem bounds (s b : Bool) :
    0 < (phase s b).a ∧ (phase s b).q ≤ 3^20 ∧ (phase s b).d ≤ 10*3^20 := by
  cases s <;> cases b <;> decide

/-- Every path in the six-piece language gives unbounded values
on the original output orbit, with either coefficient. -/
theorem tail_visitor {s b : Bool} {x y i : ℕ} (ht : Tail b x) (hx : 0 < x)
    (hy : (phase s b).atValue x (shortcutStep^[i] y)) : HasUnboundedOrbit y := by
  obtain ⟨c,v,hv,hb,hw⟩ := ht
  have large (j : ℕ) : j < v j := by
    induction j with
    | zero => simpa [hv] using hx
    | succ j ih =>
      have := rises (hw j).1 (by omega)
      omega
  apply unbounded_of_path (i := i) (e := fun j => step s (c j)) (v := v)
  · change (phase s (before (c 0))).atValue (v 0) _
    rwa [hv, hb]
  · intro j
    refine ⟨step_valid s (c j), (hw j).1, ?_⟩
    exact congrArg (phase s) (hw j).2
  · intro M
    let j := 3^20 * M + 10*3^20
    let f := phase s (before (c j))
    refine ⟨j, ?_⟩
    change f.q * M + f.d < f.a * v j + f.c
    obtain ⟨ha,hq,hd⟩ := bounds s (before (c j))
    have hl : v j ≤ f.a * v j := Nat.le_mul_of_pos_left _ ha
    have hu : f.q * M + f.d ≤ j := Nat.add_le_add (Nat.mul_le_mul_right _ hq) hd
    have := large j
    omega

/-- The last three binary digits of the visitor are 111. This
ensures the visitor has no initial 110 packet. -/
def Cheaper (m : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ y < m ∧ y % 8 = 7 ∧ HasUnboundedOrbit y

private theorem first_positive {x z : ℕ} {b : Bool} (hx : 0 < x)
    (h : Reads (First b) x z) : 0 < z :=
  lt_trans hx (rises h hx)


def entry (d : ℕ) (b : Bool) : Edge :=
  let c := First b
  ⟨⟨B₀, 3^d, 3^d, 0⟩, phase true b, 8^len c, 9^len c,
    bias c, 3*len c, if d = 18 then 26359307694 else
      if b then 31075339046 else 589503918⟩

private theorem entry_valid {d : ℕ} {b : Bool}
    (hd : (d = 18 ∧ b = true) ∨ d = 16) : (entry d b).valid := by
  rcases hd with ⟨rfl,rfl⟩ | rfl
  · decide +kernel
  · cases b <;> decide +kernel

/-- Spend 2*n-d odd steps at the signed fixed point -1.
The price is compared to the actual caller, allowing a fresh
entry later in the stream. -/
theorem signed_start {w d n m : ℕ} {b : Bool}
    (hd : (d = 18 ∧ b = true) ∨ d = 16) (hw : 0 < w) (hn : d+3 ≤ 2*n)
    (hc : B₀*2^(2*n-d)*w ≤ m) (ho : Opening b (9^n*w)) : Cheaper m := by
  obtain ⟨z,hz,ht⟩ := ho
  let k := 2*n-d
  let y := 2^k*(B₀*w)-1
  have hp : 0 < B₀*w := by unfold B₀; positivity
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hpow : 8 ≤ (2:ℕ)^k := show (2:ℕ)^3 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk
  have hlo : 8 ≤ 2^k*(B₀*w) := hpow.trans (Nat.le_mul_of_pos_right _ hp)
  have hig : 2^k*(B₀*w) ≤ m := by
    rw [← mul_assoc, mul_comm (2^k) B₀]
    exact hc
  refine ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, ?_, ?_⟩
  · have h8 : 8 ∣ 2^k*(B₀*w) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) _
    obtain ⟨a,ha⟩ := h8
    dsimp only [y]; omega
  · have head : (entry d b).src.atValue (9^n*w) (shortcutStep^[k] y) := by
      change 3^d*shortcutStep^[k] (2^k*(B₀*w)-1) + 3^d = B₀*(9^n*w)+0
      rw [adaptive_odd_shift _ _ hp, ← Nat.mul_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by positivity : 0 < 3^k*(B₀*w)),
        ← mul_assoc, ← pow_add, show d+k = 2*n by dsimp [k]; omega, pow_mul]
      change 9^n*(B₀*w) = B₀*(9^n*w)+0
      ring
    have hit := Edge.advance (e := entry d b) (entry_valid hd) (v := 9^n*w)
      (w := z) hz head
    apply tail_visitor (s := true) (i := (entry d b).h+k) ht
      (first_positive (by positivity) hz)
    rw [iterate_add_apply]
    exact hit

/-- The displayed affine inverse at a short opening has denominator
a power of two. A residue certificate recovers the integer visitor. -/
def inverse (n : ℕ) : Chart :=
  let r := if n ≤ 5 then 8 else if n ≤ 8 then 9 else if n ≤ 12 then 10 else 11
  let d := if n ≤ 5 then 9189605 else if n ≤ 8 then 8655607 else
    if n ≤ 12 then 5681405 else 3291903
  ⟨A₀*3^(2*n+2-r), 2^(33-r), d, 0⟩

def witness (n : ℕ) : ℕ :=
  match n with
  | 3 => 56087913111
  | 4 => 29138482591
  | 5 => 18508604007
  | 6 => 47869496047
  | 7 => 66402812215
  | 8 => 68462069567
  | 9 => 38148886279
  | 10 => 65322744463
  | 11 => 68342062039
  | 12 => 22864557279
  | 13 => 48353490855
  | 14 => 5372610095
  | 15 => 54045438583
  | _ => 0

def firstEdge (n : ℕ) : Edge :=
  let h := if n ≤ 5 then 11 else if n ≤ 8 then 12 else if n ≤ 12 then 13 else 14
  let r := if n ≤ 5 then 1791 else if n ≤ 8 then 2559 else if n ≤ 12 then 7167 else 10239
  ⟨inverse n, phase false true, 8^12, 9^12*9^n, bias up, h, r⟩

def InverseCheck (n : ℕ) : Prop :=
  let e := firstEdge n
  let f := inverse n
  let w := witness n
  let y := (f.a*w-f.d)/f.q
  e.valid ∧ w < e.p ∧ (e.u*w + e.b) % e.p = 0 ∧ Nat.Coprime e.p e.u ∧
    f.atValue w y ∧ y % 8 = 7 ∧ 8*f.q ∣ e.p ∧ 0 < f.q ∧
    f.a + 5*f.q < f.q*(2*8^n)

instance (n : ℕ) : Decidable (InverseCheck n) := by
  unfold InverseCheck Chart.atValue
  infer_instance

private theorem inverse_check {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 15) : InverseCheck n := by
  interval_cases n <;> decide +kernel

private theorem pick {n w z : ℕ} (hw : 0 < w) (hc : InverseCheck n)
    (hi : (firstEdge n).input w z) :
    ∃ y : ℕ, 0 < y ∧ y < 2*8^n*w-5 ∧ y % 8 = 7 ∧ (inverse n).atValue w y := by
  let e := firstEdge n
  let f := inverse n
  let w₀ := witness n
  let y₀ := (f.a*w₀-f.d)/f.q
  obtain ⟨_,hr,hc0,hcop,hh,h7,⟨k,hk⟩,hq,hs⟩ := hc
  have hh₀ : f.q*y₀ + f.d = f.a*w₀ := by
    change f.q*y₀ + f.d = f.a*w₀ + 0 at hh
    simpa only [Nat.add_zero] using hh
  have he : e.u*w + e.b = e.p*z := hi.symm
  have ht : Nat.ModEq e.p (e.u*w + e.b) (e.u*w₀ + e.b) := by
    unfold Nat.ModEq
    rw [he, Nat.mul_mod_right]
    exact hc0.symm
  have hw₀ : Nat.ModEq e.p w w₀ :=
    Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ht)
  let t := w/e.p
  have hwt : w = w₀ + (8*f.q*k)*t := by
    have hj : w % e.p = w₀ := Eq.trans hw₀ (Nat.mod_eq_of_lt hr)
    calc
      w = w % e.p + e.p*(w/e.p) := (Nat.mod_add_div w e.p).symm
      _ = w₀ + (8*f.q*k)*t := by
        change e.p = 8*f.q*k at hk
        dsimp only [t]
        rw [hj, hk]
  let y := y₀ + 8*(f.a*k*t)
  have hy : f.q*y + f.d = f.a*w := by
    conv_rhs => rw [hwt]
    dsimp only [y]
    linear_combination hh₀
  have hres : y % 8 = 7 := by
    change y₀ % 8 = 7 at h7
    exact (Nat.add_mul_mod_self_left y₀ 8 (f.a*k*t)).trans h7
  have hsmall : y + 5 < 2*8^n*w := by
    change f.a + 5*f.q < f.q*(2*8^n) at hs
    have hx : f.q*(y+5) < f.q*(2*8^n*w) := by
      calc
        _ ≤ f.a*w + 5*f.q := by rw [← hy]; nlinarith
        _ ≤ f.a*w + 5*f.q*w := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hw) _
        _ = (f.a + 5*f.q)*w := (Nat.add_mul _ _ _).symm
        _ < f.q*(2*8^n)*w := Nat.mul_lt_mul_of_pos_right hs hw
        _ = _ := mul_assoc _ _ _
    exact Nat.lt_of_mul_lt_mul_left hx
  have hpos : 7 ≤ y := le_trans (le_of_eq hres.symm) (Nat.mod_le y 8)
  exact ⟨y, lt_of_lt_of_le (by decide : 0 < 7) hpos, by omega, hres, show f.q*y+f.d = f.a*w+0 by simpa using hy⟩

theorem short_start {w n : ℕ} (hw : 0 < w) (hn : 3 ≤ n) (hu : n ≤ 15)
    (ho : Opening true (9^n*w)) : Cheaper (2*8^n*w-5) := by
  obtain ⟨z,hz,ht⟩ := ho
  have h := inverse_check hn hu
  have hi : (firstEdge n).input w z := by
    change 8^12*z = 9^12*9^n*w + bias up
    rw [mul_assoc]
    exact hz
  obtain ⟨y,hy,hc,h7,hf⟩ := pick hw h hi
  refine ⟨y,hy,hc,h7,?_⟩
  apply tail_visitor (s := false) (i := (firstEdge n).h) ht
    (first_positive (by positivity) hz)
  exact Edge.advance h.1 hi hf

private theorem scaled {d n₀ n w : ℕ} (hw : 0 < w) (hd : d ≤ 2*n₀)
    (hn : n₀ ≤ n) (hb : B₀*2^(2*n₀-d)+5 ≤ 2*8^n₀) :
    B₀*2^(2*n-d)*w ≤ 2*8^n*w-5 := by
  have price : B₀*2^(2*n-d)+5 ≤ 2*8^n := by
    induction n, hn using Nat.le_induction with
    | base => exact hb
    | succ n hn ih =>
      rw [show 2*(n+1)-d = (2*n-d)+2 by omega, pow_add, pow_succ 8]
      rw [← mul_assoc B₀, show (2:ℕ)^2 = 4 by decide]
      omega
  have hh := Nat.mul_le_mul_right w price
  rw [Nat.add_mul] at hh
  omega

private theorem budget {x z : ℕ} (hx : 512 ≤ x)
    (hz : 8^17*(8^22*z) ≤ 9^18*x+8^17) :
    B₀*2^26*z ≤ 2*x-5 := by
  norm_num [B₀] at hz ⊢
  omega

/-- Only a bounded first clock can require this restart.
Its new witness is paid at the original start. -/
theorem restart_price {n w k l : ℕ} (hw : 0 < w) (hn : 3 ≤ n) (hu : n ≤ 17)
    (hk : 21 ≤ k) (hi : 8*(8^k*l) = 9*(9^n*w)+1) :
    B₀*2^(2*k-16)*l ≤ 2*8^n*w-5 := by
  have ratio : 8^17*9^n ≤ 9^17*8^n := by interval_cases n <;> decide +kernel
  have hx : 512 ≤ 8^n*w :=
    le_trans (show 8^3 ≤ (8:ℕ)^n from Nat.pow_le_pow_right (by decide) hn)
      (Nat.le_mul_of_pos_right _ hw)
  have hz : 8^17*(8^22*(8^(k-21)*l)) ≤ 9^18*(8^n*w)+8^17 := by
    have he : 8^22*(8^(k-21)*l) = 8*(8^k*l) := by
      rw [← mul_assoc, ← pow_add, show 22+(k-21)=k+1 by omega, pow_succ', mul_assoc]
    rw [he,hi,Nat.mul_add,mul_one]
    apply Nat.add_le_add_right
    calc
      _ = 9*((8^17*9^n)*w) := by ring
      _ ≤ 9*((9^17*8^n)*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ratio)
      _ = _ := by ring
  have hpow : (2:ℕ)^(2*k-16) ≤ 2^26*8^(k-21) := by
    rw [show 2*k-16 = 26+2*(k-21) by omega, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  rw [mul_assoc 2]
  refine le_trans (Nat.mul_le_mul_right l (Nat.mul_le_mul_left B₀ hpow)) ?_
  rw [← mul_assoc B₀, mul_assoc (B₀ * 2^26)]
  exact budget hx hz

/-- Disjuncts are a long one-run, an isolated first one with
a long opening, and an isolated first one with a short opening. -/
def Separated (n w : ℕ) : Prop :=
  Opening true (9^n*w) ∨
  (18 ≤ n ∧ Opening false (9^n*w)) ∨
  (n ≤ 17 ∧ ∃ k l, 21 ≤ k ∧ 0 < l ∧ 8*(8^k*l) = 9*(9^n*w)+1 ∧
    ∃ b, Opening b (9^k*l))

theorem descent {n w : ℕ} (hn : 3 ≤ n) (hw : 0 < w) (h : Separated n w) :
    Cheaper (2*8^n*w-5) := by
  rcases h with h | ⟨hn',h⟩ | ⟨hu,k,l,hk,hl,hr,b,h⟩
  · by_cases hu : n ≤ 15
    · exact short_start hw hn hu h
    · exact signed_start (d := 18) (Or.inl ⟨rfl,rfl⟩) hw (by omega)
        (scaled (n₀ := 16) hw (by decide) (by omega) (by decide +kernel)) h
  · exact signed_start (d := 16) (Or.inr rfl) hw (by omega)
      (scaled (n₀ := 18) hw (by decide) hn' (by decide +kernel)) h
  · exact signed_start (d := 16) (Or.inr rfl) hl (by omega)
      (restart_price hw hn hu hk hr) h

/-- It suffices to assume boundedness of cheaper starts beginning 111. -/
theorem must_exit {n w : ℕ} (hn : 3 ≤ n) (hw : 0 < w)
    (hmin : ∀ y, 0 < y → y < 2*8^n*w-5 → y % 8 = 7 → HasBoundedOrbit y) :
    ¬ Separated n w := by
  intro h
  obtain ⟨y,hp,hl,h7,hu⟩ := descent hn hw h
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu (hmin y hp hl h7)

#print axioms step_valid
#print axioms tail_visitor
#print axioms short_start
#print axioms signed_start
#print axioms restart_price
#print axioms descent
#print axioms must_exit

end CollatzConjecture.SignedPacketSeparated
