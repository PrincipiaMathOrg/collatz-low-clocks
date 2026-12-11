import Mathlib
import Collatz.Community.Ledger.TriplingPositiveGermAlignment

/-! Exact aligned-contact replay for the lower-selected clock-three (1,3)
mixed germ in Principia findings n-7544727f35 and n-ac778ea033. -/
namespace CollatzConjecture.TriplingFace128LowerFork

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

inductive ContactKind where
  | interval
  | direct
  | reverse
  deriving DecidableEq, Repr

private def kinds : List ContactKind := [.interval, .direct, .reverse]

private def capDen : ContactKind → Nat
  | .interval => 27 * 38
  | .direct => 27
  | .reverse => 3

private def capOK (limitDen num den : Nat) : Bool :=
  decide (num * limitDen ≤ 16 * den)

private def residueOK (kind : ContactKind) (num den : Int) : Bool :=
  match kind with
  | .interval => decide (0 < num)
  | .direct => (num - den) % 9 == 0
  | .reverse => (num - 8 * den) % 81 == 0

private def positiveStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def signedStep (n : Int) : Int :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def signedFinish (n : Int) (evenLeft fuel : Nat) : Option Bool :=
  if n == -1 then
    some (evenLeft == 0)
  else
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if n % 2 = 0 then
        if evenLeft = 0 then some false
        else signedFinish (signedStep n) (evenLeft - 1) fuel
      else signedFinish (signedStep n) evenLeft fuel

structure Hit where
  kind : ContactKind
  twiceScale : Nat
  shadow : Nat
  netLength : Nat
  extraHalvings : Nat
  numerator : Nat
  denominator : Nat
  signedNumerator : Int
  deriving DecidableEq, Repr

private def matchedAt
    (kind : ContactKind) (limitDen a Y Z k h : Nat) : Nat → Nat → Option (List Hit)
  | 0, e =>
    let p := a * 2^k * 3^e
    let q := 2 * 3^(k-h)
    if capOK limitDen p q then none else some []
  | fuel + 1, e =>
    let p := a * 2^k * 3^e
    let q := 2 * 3^(k-h)
    if !capOK limitDen p q then
      some []
    else do
      let tail ← matchedAt kind limitDen a Y Z k h fuel (e+1)
      let signed := (Z : Int) - (100 * a * 3^e : Nat)
      if 0 ≤ signed then
        pure tail
      else
        let accepted ← signedFinish signed e 300
        if accepted then
          pure (⟨kind,a,Y,k,e,p,q,Int.ofNat (Y*q) - Int.ofNat (200*p)⟩ :: tail)
        else pure tail

private def matchedPath
    (kind : ContactKind) (limitDen a Y : Nat) : Nat → Nat → Nat → Nat → Option (List Hit)
  | 0, Z, _, _ => if Z == 1 then some [] else none
  | fuel+1, Z, k, h =>
    if Z == 1 then some []
    else do
      let atThis ←
        if 100*a ≤ Z+1 then matchedAt kind limitDen a Y Z k h (k+4) 0
        else some []
      let rest ← matchedPath kind limitDen a Y fuel (positiveStep Z) (k+1)
        (if Z % 2 = 0 then h+1 else h)
      pure (atThis ++ rest)

private def matchedKind (kind : ContactKind) (limitDen : Nat) : Option (List Hit) := do
  let seeds : List Nat := (List.range (3200 / limitDen)).map (· + 1)
  let rows ← (seeds.filter (fun y => residueOK kind (Int.ofNat y) 1)).mapM fun Y => do
    let lo ← matchedPath kind limitDen 1 Y 300 Y 0 0
    let hi ← matchedPath kind limitDen 2 Y 300 Y 0 0
    pure (lo ++ hi)
  pure rows.flatten

private def unmatchedKind (kind : ContactKind) (limitDen : Nat) : List (Nat × Nat × Nat) :=
  [1,2].flatMap fun a =>
    [1,2,3,4,5].flatMap fun ell =>
      [0,1].filterMap fun h =>
        let p := a * 3^(ell+h)
        let q := 2^(ell+1)
        let shadowNum : Int := Int.ofNat (200*p) - Int.ofNat ((1+h)*q)
        if capOK limitDen p q && residueOK kind shadowNum q then some (a,ell,h) else none

def alignedMatches : Option (List Hit) := do
  let rows ← kinds.mapM (fun kind => matchedKind kind (capDen kind))
  pure rows.flatten

def unmatchedMatches : List (Nat × Nat × Nat) :=
  kinds.flatMap (fun kind => unmatchedKind kind (capDen kind))

theorem firstContactReplay :
    alignedMatches = some [⟨.reverse, 2, 1061, 4, 0, 32, 6, -34⟩] ∧
    unmatchedMatches = [] := by
  decide +kernel

/-- At slope cap 1/2, the only interval candidate is the marked lower
representative itself. The corresponding price multiplier is 32/27. -/
theorem minimumIntervalAtHalf :
    matchedKind .interval 32 = some [⟨.interval,1,99,0,0,1,2,-2⟩] ∧
    unmatchedKind .interval 32 = [] := by
  decide +kernel

theorem noOmittedUnmatched {a ell h : Nat} (ha : 1≤a)
    (hell : 1≤ell) (cap : a * 3^(ell+h) * 3 ≤ 16 * 2^(ell+1)) :
    ell ≤ 5 ∧ h ≤ 1 := by
  -- Divide out the common powers before comparing consecutive exponents.
  have rising (i : Nat) : 2^i ≤ 3^i := Nat.pow_le_pow_left (by decide) i
  constructor
  · by_cases deep : ell ≤ 5
    · exact deep
    · obtain ⟨j, rfl⟩ : ∃ j, ell=6+j := ⟨ell-6, by omega⟩
      rw [show 6+j+h=6+(j+h) by omega, Nat.pow_add 3 6 (j+h), show 6+j+1=7+j by omega, Nat.pow_add 2 7 j] at cap
      change a*(729*3^(j+h))*3 ≤ 16*(128*2^j) at cap
      have hd : 3^j ≤ 3^(j+h) := Nat.pow_le_pow_right (by decide) (by omega)
      have hs := Nat.mul_le_mul_left 729 (Nat.le_trans (rising j) hd)
      have hh := Nat.mul_le_mul ha hs
      have hp := Nat.mul_le_mul_right 3 hh
      have qpos : 0 < 2^j := Nat.two_pow_pos j
      omega
  · by_cases tall : h ≤ 1
    · exact tall
    · obtain ⟨i, rfl⟩ : ∃ i, ell=1+i := ⟨ell-1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, h=2+j := ⟨h-2, by omega⟩
      rw [show 1+i+(2+j)=3+(i+j) by omega, Nat.pow_add 3 3 (i+j), show 1+i+1=2+i by omega, Nat.pow_add 2 2 i] at cap
      change a*(27*3^(i+j))*3 ≤ 16*(4*2^i) at cap
      have hd : 3^i ≤ 3^(i+j) := Nat.pow_le_pow_right (by decide) (by omega)
      have hs := Nat.mul_le_mul_left 27 (Nat.le_trans (rising i) hd)
      have hh := Nat.mul_le_mul ha hs
      have hp := Nat.mul_le_mul_right 3 hh
      have qpos : 0 < 2^i := Nat.two_pow_pos i
      omega

theorem reverseCandidateBuysParent {u v x c : Nat}
    (shape : 27*u = 1+8*v) (line : 3*x+1 = 16*v) (gate : x+1 = 9*c) :
    c=2*u ∧ ¬ c<2*u := by omega

theorem reverseCandidateFailsStrictRank {W : Nat → Nat} {u v x c : Nat}
    (shape : 27*u = 1+8*v) (line : 3*x+1 = 16*v) (gate : x+1 = 9*c) :
    ¬ W c < W (2*u) := by
  rw [(reverseCandidateBuysParent shape line gate).1]
  exact Nat.lt_irrefl _

#print axioms reverseCandidateFailsStrictRank
#print axioms firstContactReplay
#print axioms minimumIntervalAtHalf
#print axioms noOmittedUnmatched
#print axioms reverseCandidateBuysParent

end CollatzConjecture.TriplingFace128LowerFork


namespace CollatzConjecture.TriplingFace128LowerFork

open Function TriplingMixedFork

/-- Normalize slopes to X/2. The two marked towers have N+1 equal to
100 and 200. Every matched contact at the most generous budget cap
has an integral shadow in the finite replay's range. -/
theorem matchedContactInput {q : ℤ} (hq : q%2=1) (qp : 0<q)
    {s y : TriplingMixedFork.State} {r j k : ℕ}
    (bin : s.bin=0) (ter : s.ter=100) (slope : s.slope=1)
    (unit : MixedPositiveShadow.ThreeIntegral (y.ter-1))
    (cut : y.slope ≤ 32/3)
    (join : (step q)^[j] ((scale 2)^[r] s) = (step q)^[j+k] y) :
    ∃ m : ℕ, (0 < m) ∧ (m ≤ 1066) ∧ (y.ter = (m : ℚ) + 1) := by
  have ter99 : s.ter = (99:ℚ)+1 := by rw [show (99:ℚ)+1=100 by norm_num]; exact ter
  obtain ⟨m, e, hm, mp, hs⟩ :=
    MixedAlignment.aligned hq qp (N:=99) (by decide) bin ter99 slope unit join
  let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
  obtain ⟨_, _, _, heq, hlt⟩ := hs
  have posB : ∀ (n : ℕ) (st : MixedFreeProfiles.State), 0<st.b →
      0<(MixedFreeProfiles.orbit n st).b := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro st h
      apply ih
      unfold MixedFreeProfiles.advance
      split <;> simp_all
  have sb : (0:ℚ)<S.b := by
    exact_mod_cast posB k ⟨m,1,1⟩ (show 0<(1:ℕ) by decide)
  change m*S.b < 100*2^r*S.a*3^e at hlt
  have pay : (m:ℚ)*S.b < (100*y.slope)*S.b := by
    calc
      (m:ℚ)*S.b < (100:ℚ)*2^r*S.a*3^e := by exact_mod_cast hlt
      _ = 100*(y.slope*(S.b:ℚ)) := by
        have heq' : y.slope*(S.b:ℚ) = (S.a:ℚ)*2^r*3^e := heq
        rw [heq']
        ring
      _ = (100*y.slope)*S.b := by ring
  have pay' : (S.b:ℚ)*m < (S.b:ℚ)*(100*y.slope) := by
    calc
      _ = (m:ℚ)*S.b := mul_comm _ _
      _ < (100*y.slope)*S.b := pay
      _ = _ := mul_comm _ _
  have small : (m:ℚ)<100*y.slope := (mul_lt_mul_iff_right₀ sb).mp pay' 
  have mlt : (m:ℚ)<1067 := by linarith
  have mnat : m<1067 := by exact_mod_cast mlt
  exact ⟨m, mp, by omega, hm⟩

end CollatzConjecture.TriplingFace128LowerFork
