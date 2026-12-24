import Mathlib

/-!
# Menu tree and negative-endpoint search of n-1c99f3c9e2, as kernel `decide`

A faithful computable transcription over `ℚ` of the exact checker in research note
n-1c99f3c9e2 (functions `letters`, `step`, `budget`, `extend`, `live`, `tree`, `menu`,
`negative`, and the three-state letter checks at the end of `verify()`), following the
Lean-ready split (G), (H) of n-25e7723694.

Fuel conventions (all checked, none silently truncating):
* `v2` gets fuel `d+h+1`, so any valuation above `d+h` is reported as `d+h+1` and rejected,
  exactly as the checker's test `1 ≤ e ≤ d+h`.
* `tree` gets fuel 9 from words of length 1, i.e. it may expand only words of length < 10
  (the checker's `assert len(w)<10`); on exhaustion it returns `none`, so `menuOpt.isSome`
  certifies that the assertion never fires.
* In `negative`, the `e`-loop returns `true` (the conservative answer) on exhaustion, and the
  `h`/`N` loops emit the poison pair `(1000,0)` on exhaustion; the theorems below exclude both.
-/

namespace MixedTieMenuCertificate

/-- A letter `(X mod 3, Y mod 3, d, q, previous digit must be one)`. -/
structure Letter where
  x : ℕ
  y : ℕ
  d : ℕ
  q : ℤ
  t : Bool

/-- The 12 letters of n-1c99f3c9e2, in the checker's order. -/
def letters : List Letter :=
  [⟨1,2,1,0,false⟩, ⟨2,2,1,0,false⟩, ⟨1,1,2,0,false⟩, ⟨2,1,2,0,false⟩,
   ⟨1,2,2,2,false⟩, ⟨1,1,3,2,false⟩, ⟨1,1,2,-6,false⟩, ⟨2,1,2,6,false⟩,
   ⟨2,1,2,-6,true⟩, ⟨2,2,2,14,true⟩, ⟨2,1,3,-4,true⟩, ⟨2,1,3,14,true⟩]

def L (k : ℕ) : Letter := letters.getD k ⟨0, 0, 0, 0, false⟩

/-- `b = 2^d - 2 - q`. -/
def bOf (l : Letter) : ℤ := 2 ^ l.d - 2 - l.q

def qmax (a b : ℚ) : ℚ := if a ≤ b then b else a
def qmin (a b : ℚ) : ℚ := if a ≤ b then a else b

/-- 2-adic valuation with fuel. -/
def v2 : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, B => if B % 2 = 0 then v2 n (B / 2) + 1 else 0

/-- The checker's `step`: `2^e N' = 3N - 1 + 2^h b`, `h' = d + h - e`, `1 ≤ e ≤ d+h`. -/
def step (k h : ℕ) (N : ℤ) : Option (ℕ × ℤ) :=
  let l := L k
  let B : ℤ := 3 * N - 1 + 2 ^ h * bOf l
  if B = 0 then none else
  let e := v2 (l.d + h + 1) B
  if 1 ≤ e ∧ e ≤ l.d + h then some (l.d + h - e, B / 2 ^ e) else none

def f1 (p : ℕ × ℤ) : ℚ := ((1 - p.2 : ℤ) : ℚ) / ((2 ^ p.1 : ℕ) : ℚ)
def f2 (p : ℕ × ℤ) : ℚ := ((3 * p.2 - 2 * 2 ^ p.1 - 1 : ℤ) : ℚ) / ((3 * 2 ^ p.1 : ℕ) : ℚ)

/-- The joint visitor test (3). -/
def budget : List (ℕ × ℤ) → ℚ → Bool
  | [], _ => false
  | p :: ps, F =>
    decide (1 + ps.foldl (fun a r => qmax a (f1 r)) (f1 p)
              + ps.foldl (fun a r => qmax a (f2 r)) (f2 p) < F)

/-- State `(x, previous d, carried pairs, upper bound on F)`. -/
structure State where
  x : ℕ
  prev : ℕ
  cs : List (ℕ × ℤ)
  F : ℚ

/-- All carried pairs stepped, plus the fresh launch `(0,1)`; `none` if one step fails. -/
def stepAll (k : ℕ) : List (ℕ × ℤ) → Option (List (ℕ × ℤ))
  | [] => some [(0, 1)]
  | p :: ps =>
    match step k p.1 p.2, stepAll k ps with
    | some u, some r => some (r.insert u)
    | _, _ => none

def extend (s : State) (k : ℕ) : Option State :=
  let l := L k
  if s.x ≠ l.x ∨ (l.t = true ∧ s.prev ≠ 1) then none else
  let F := if 6 ≤ k then qmin s.F 7 else s.F
  if budget s.cs F = false then none else
  match stepAll k s.cs with
  | none => none
  | some ns =>
    let F' := (3 * F - 1) / ((2 ^ l.d : ℕ) : ℚ)
    if budget ns F' = false then none else some ⟨l.y, l.d, ns, F'⟩

def live : ℕ → State → Bool
  | 0, _ => true
  | n + 1, s => (List.range 12).any fun j =>
    match extend s j with
    | some v => live n v
    | none => false

def tree : ℕ → List ℕ → State → ℤ → ℕ → Option (List (List ℕ × State))
  | 0, w, s, B, _ =>
    if 0 < B then (if live 2 s then some [(w, s)] else some []) else none
  | f + 1, w, s, B, D =>
    if 0 < B then (if live 2 s then some [(w, s)] else some []) else
    (List.range 12).foldr (fun k acc =>
      match acc, extend s k with
      | none, _ => none
      | some r, none => some r
      | some r, some v =>
        match tree f (w ++ [k]) v (3 * B + 2 ^ D * bOf (L k)) (D + (L k).d) with
        | none => none
        | some t => some (t ++ r)) (some [])

def menuOpt : Option (List (List ℕ × State)) :=
  [7, 9, 11].foldr (fun k acc =>
    match acc, extend ⟨(L k).x, 1, [(0, 1)], 7⟩ k with
    | some r, some s => (tree 9 [k] s (bOf (L k)) (L k).d).map (· ++ r)
    | _, _ => none) (some [])

def menu : List (List ℕ × State) := menuOpt.getD []

/-- `c_0 = 0`, `c_{j+1} = (3 c_j + b_j) / 2^{d_j}`. -/
def cvals : List ℕ → ℚ → List ℚ
  | [], c => [c]
  | k :: ks, c => c :: cvals ks ((3 * c + (bOf (L k) : ℚ)) / ((2 ^ (L k).d : ℕ) : ℚ))

/-- `M_j = (3/2)^j - 1`. -/
def Mv (j : ℕ) : ℚ := ((3 ^ j : ℕ) : ℚ) / ((2 ^ j : ℕ) : ℚ) - 1

def pre (c : List ℚ) (j h : ℕ) (A : ℚ) : Option Bool :=
  let N := ((2 ^ h : ℕ) : ℚ) * c.getD j 0 - A
  if N.den ≠ 1 ∨ N.num % 2 ≠ 1 then some false
  else if Mv j ≤ A then some false
  else if A ≤ 0 then some true else none

def eloop (P : ℕ → ℚ → Bool) (d h : ℕ) (A M : ℚ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, e =>
    if ((2 ^ e : ℕ) : ℚ) * A < 3 * M + 1 then
      (P (h + e - d) ((((2 ^ e : ℕ) : ℚ) * A - 1) / 3) || eloop P d h A M f (e + 1))
    else false

def possible (w : List ℕ) (c : List ℚ) : ℕ → ℕ → ℚ → Bool
  | 0, h, A => (pre c 0 h A).getD true
  | i + 1, h, A =>
    match pre c (i + 1) h A with
    | some b => b
    | none =>
      let d := (L (w.getD i 0)).d
      eloop (possible w c i) d h A (Mv i) 64 (max 1 (d - h))

def nloop (w : List ℕ) (c : List ℚ) (m h : ℕ) (cm : ℚ) : ℕ → ℤ → List (ℕ × ℤ)
  | 0, _ => [(1000, 0)]
  | f + 1, N =>
    let A := ((2 ^ h : ℕ) : ℚ) * cm - (N : ℚ)
    if A < Mv m then
      (if possible w c m h A then [(h, N)] else []) ++ nloop w c m h cm f (N - 2)
    else []

def hloop (w : List ℕ) (c : List ℚ) (m : ℕ) (cm : ℚ) : ℕ → ℕ → List (ℕ × ℤ)
  | 0, _ => [(1000, 0)]
  | f + 1, h =>
    if ((2 ^ h : ℕ) : ℚ) * cm + 1 < Mv m then
      nloop w c m h cm 64 (-1) ++ hloop w c m cm f (h + 1)
    else []

/-- The conservative backwards negative-endpoint search. -/
def negative (w : List ℕ) : List (ℕ × ℤ) :=
  let c := cvals w 0
  hloop w c w.length (c.getD w.length 0) 64 0

/-- The three-state letter checks at the end of `verify()`. -/
def letterOK (k : ℕ) : Bool :=
  let l := L k
  let b := bOf l
  (decide (b < 0) == [7, 9, 11].contains k) && (decide (b = 0) == [0, 1, 4].contains k) &&
  ([((0 : ℕ), (2 : ℕ)), (1, 1), (1, 2)].all fun hm =>
    let h := hm.1
    if l.x ≠ hm.2 then true
    else if h = 0 ∧ k = 11 then true
    else if h = 1 ∧ l.x = 2 ∧ (l.t = true ∨ k = 7) then true
    else match step k h (-1) with
      | none => true
      | some u =>
        if 0 < u.2 then true else
        decide (u.2 = -1 ∧ ((u.1 = 0 ∧ l.y = 2) ∨ (u.1 = 1 ∧ l.y = 1 ∧ h = 0 ∧ l.d = 2) ∨
          (u.1 = 1 ∧ l.y = 2 ∧ h = 1 ∧ l.x = 1 ∧ l.d = 2))))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The menu tree terminates within fuel (the checker's `len(w) < 10` never fails). -/
theorem menu_isSome : menuOpt.isSome = true := by decide +kernel

/-- (G) The 25 adverse words. -/
theorem menu_words : menu.map Prod.fst =
    [[7,0,3,0,3,0,3], [7,0,3,0,3,0,8], [7,0,3,0,3,0,10], [7,0,3,0,3,4,1,3],
     [7,0,3,0,3,4,1,8], [7,0,3,0,3,5], [7,0,3,0,3,6], [7,0,3,0,8], [7,0,3,0,10],
     [7,0,3,4,1,3,0,3], [7,0,3,4,1,3,0,8], [7,0,3,4,1,3,5], [7,0,3,4,1,8], [7,0,3,5],
     [7,0,3,6], [7,0,8], [7,0,10], [7,4,1,3,0,3], [7,4,1,3,0,8], [7,4,1,3,5], [7,4,1,8],
     [7,5], [7,6], [9,3,2,2,0,3], [11,2,0,3]] := by decide +kernel

theorem menu_length : (menu.map Prod.fst).length = 25 ∧
    ∀ w ∈ menu.map Prod.fst, w.length ≤ 8 := by decide +kernel

/-- (H) The only possible negative endpoint is `(h,N) = (1,-1)`, with `x = 1` and `F̄ ≤ 5`. -/
theorem negative_menu : ∀ p ∈ menu, negative p.1 = [] ∨
    (negative p.1 = [(1, -1)] ∧ p.2.x = 1 ∧ p.2.F ≤ 5) := by decide +kernel

/-- Exactly five risky words. -/
theorem risky_words : (menu.filter fun p => !(negative p.1).isEmpty).map Prod.fst =
    [[7,0,3,0,3,0,3], [7,0,3,0,3,4,1,3], [7,0,3,4,1,3,0,3], [7,4,1,3,0,3], [11,2,0,3]] := by
  decide +kernel

/-- Every menu word has `c > 0` (the checker's `assert c[-1]>0`). -/
theorem menu_c_pos : ∀ w ∈ menu.map Prod.fst, 0 < (cvals w 0).getD w.length 0 := by
  decide +kernel

/-- The letter sign table and the three-state letter checks of `verify()`. -/
theorem letter_checks : (List.range 12).all letterOK = true := by decide +kernel

end MixedTieMenuCertificate
