import Collatz.Community.Ledger.WalletFailureCensus

/-! Row-40 failure transfer under joint arm coalescence (n-0c021738eb, Lemma T).
(1) `Strict` and `Funded` depend on the clocks `(g,j)` only through `g+j`.
(2) The shifted shortcut `Path` composes, splits and is deterministic.
(3) If both arms of a second donor `u2` meet the arms of a failure's donor
at a common point with equal odd counts and matching time offset, the
failure transfers to `u2` with the same row, side, buyer, `h`, `k` and
`g+j`, hence the same `L` and `K`. -/

namespace CollatzConjecture.Row40FailureTransfer
open WalletPositiveFareFloor (Path)
open WalletCriticalSampleCheck (Row axis)
open WalletChartNaturalPrice (W D Match)
open WalletLadderWords (C)
open WalletClockFailureTimes (Failure K L)
open WalletChartAllMembers (Funded)
open WalletChartSurplus (Strict)

/-! ### (1) Dependence on `g + j` only -/

theorem strict_shift {z : Row} {s a : Bool} {j h g j' g' : ℕ} (e : g + j = g' + j') :
    Strict z s a j h g ↔ Strict z s a j' h g' := by
  unfold Strict
  have h1 : (2:ℕ)^g*2^j = 2^g'*2^j' := by rw [← pow_add, ← pow_add, e]
  have h2 : 2^g*D*WalletChartNaturalPorts.slope z s*2^j =
      2^g'*D*WalletChartNaturalPorts.slope z s*2^j' := by
    calc 2^g*D*WalletChartNaturalPorts.slope z s*2^j
        = (2^g*2^j)*(D*WalletChartNaturalPorts.slope z s) := by ring
      _ = (2^g'*2^j')*(D*WalletChartNaturalPorts.slope z s) := by rw [h1]
      _ = _ := by ring
  rw [h2]

theorem funded_shift {z : Row} {b : Bool} {j h k g j' g' : ℕ} (e : g + j = g' + j') :
    Funded z b j h k g ↔ Funded z b j' h k g' := by
  unfold Funded
  rw [strict_shift (z:=z) (s:=b) (a:=false) (h:=h) e,
    strict_shift (z:=z) (s:=!b) (a:=true) (h:=k) e]

/-! ### (2) Paths: composition, splitting, determinism -/

theorem comp {a c : ℕ} {x w : ℤ} (p : Path a c x w) :
    ∀ {b e : ℕ} {y : ℤ}, Path b e w y → Path (a+b) (c+e) x y := by
  intro b e y q
  induction q with
  | nil => exact p
  | odd _ eq ih => exact Path.odd (ih p) eq
  | even _ eq ih => exact Path.even (ih p) eq

theorem det {a c : ℕ} {x w : ℤ} (p : Path a c x w) :
    ∀ {c' : ℕ} {w' : ℤ}, Path a c' x w' → c = c' ∧ w = w' := by
  induction p with
  | nil x =>
    intro c' w' q
    cases q
    exact ⟨rfl, rfl⟩
  | odd p e ih =>
    intro c' w' q
    cases q with
    | odd q e' =>
      obtain ⟨rfl, rfl⟩ := ih q
      exact ⟨rfl, by omega⟩
    | even q e' =>
      obtain ⟨rfl, rfl⟩ := ih q
      exfalso
      omega
  | even p e ih =>
    intro c' w' q
    cases q with
    | odd q e' =>
      obtain ⟨rfl, rfl⟩ := ih q
      exfalso
      omega
    | even q e' =>
      obtain ⟨rfl, rfl⟩ := ih q
      exact ⟨rfl, by omega⟩

theorem split {n c : ℕ} {x w : ℤ} (p : Path n c x w) :
    ∀ s ≤ n, ∃ (c1 : ℕ) (m : ℤ), c1 ≤ c ∧ Path s c1 x m ∧ Path (n-s) (c-c1) m w := by
  induction p with
  | nil x =>
    intro s hs
    obtain rfl : s = 0 := by omega
    exact ⟨0, x, le_rfl, Path.nil x, Path.nil x⟩
  | @odd j h x y z p e ih =>
    intro s hs
    rcases Nat.lt_or_ge j s with lt | le
    · obtain rfl : s = j+1 := by omega
      refine ⟨h+1, z, le_rfl, Path.odd p e, ?_⟩
      rw [Nat.sub_self, Nat.sub_self]
      exact Path.nil z
    · obtain ⟨c1, m, hc, p1, p2⟩ := ih s le
      refine ⟨c1, m, by omega, p1, ?_⟩
      rw [show j+1-s = (j-s)+1 by omega, show h+1-c1 = (h-c1)+1 by omega]
      exact Path.odd p2 e
  | @even j h x y z p e ih =>
    intro s hs
    rcases Nat.lt_or_ge j s with lt | le
    · obtain rfl : s = j+1 := by omega
      refine ⟨h, z, le_rfl, Path.even p e, ?_⟩
      rw [Nat.sub_self, Nat.sub_self]
      exact Path.nil z
    · obtain ⟨c1, m, hc, p1, p2⟩ := ih s le
      refine ⟨c1, m, hc, p1, ?_⟩
      rw [show j+1-s = (j-s)+1 by omega]
      exact Path.even p2 e

/-- Coalescence: if a path from `X` passes (at time `s'`, with `c` odd steps)
through `w`, and a path from `X2` reaches the same `w` with the same count
`c` at time `s`, then `X2` reaches the same endpoint with the same total
odd count, at time `s + (j - s')`. -/
theorem reroute {j h s s' c j2 : ℕ} {X X2 E w : ℤ} (p : Path j h X E) (hs : s' ≤ j)
    (q : Path s' c X w) (q2 : Path s c X2 w) (hj : j2 = s + (j - s')) :
    Path j2 h X2 E := by
  obtain ⟨c1, m, hc, p1, p2⟩ := split p s' hs
  obtain ⟨rfl, rfl⟩ := det p1 q
  have r := comp q2 p2
  rw [show c1 + (h - c1) = h by omega, ← hj] at r
  exact r

/-! ### (3) Transfer of a failure -/

/-- Lemma T for an arbitrary row. -/
theorem transfer (f : Failure) {u2 g2 j2 : ℕ} (time : j2 + g2 = f.j + f.g)
    (debt : W*axis f.z f.R ≤ 2^g2*C u2)
    {s s' c : ℕ} {w : ℤ}
    (lo2 : Path s c (3199029554+3^19*(u2:ℤ)) w)
    (lo1 : Path s' c (3199029554+3^19*(f.u:ℤ)) w)
    (lot : s + g2 = s' + f.g) (los : s' ≤ f.j)
    {r r' e : ℕ} {v : ℤ}
    (hi2 : Path r e (2332092543642+3^25*(u2:ℤ)) v)
    (hi1 : Path r' e (2332092543642+3^25*(f.u:ℤ)) v)
    (hit : r + g2 = r' + f.g) (his : r' ≤ f.j) :
    ∃ t : Failure, t.z = f.z ∧ t.b = f.b ∧ t.R = f.R ∧ t.j = j2 ∧ t.h = f.h ∧
      t.k = f.k ∧ t.u = u2 ∧ t.g = g2 ∧ L t = L f ∧ K t = K f := by
  have m : Match f.z f.b f.R j2 f.h f.k (u2:ℤ) :=
    ⟨reroute f.matched.1 los lo1 lo2 (by omega),
     reroute f.matched.2 his hi1 hi2 (by omega)⟩
  have fd : Funded f.z f.b j2 f.h f.k g2 := (funded_shift (by omega)).mp f.funded
  refine ⟨⟨f.z, f.b, f.R, j2, f.h, f.k, u2, g2, m, fd, debt⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  show (j2:ℤ) + g2 - (WalletPumpedContacts.clock f.z : ℤ) - 10 =
    (f.j:ℤ) + f.g - (WalletPumpedContacts.clock f.z : ℤ) - 10
  omega

/-- Lemma T on row 40, as stated in the part. -/
theorem transfer40 (f : Failure) (row : f.z = .r40) {u2 g2 j2 : ℕ}
    (time : j2 + g2 = f.j + f.g)
    (debt : W*axis f.z f.R ≤ 2^g2*C u2)
    {s s' c : ℕ} {w : ℤ}
    (lo2 : Path s c (3199029554+3^19*(u2:ℤ)) w)
    (lo1 : Path s' c (3199029554+3^19*(f.u:ℤ)) w)
    (lot : s + g2 = s' + f.g) (los : s' ≤ f.j)
    {r r' e : ℕ} {v : ℤ}
    (hi2 : Path r e (2332092543642+3^25*(u2:ℤ)) v)
    (hi1 : Path r' e (2332092543642+3^25*(f.u:ℤ)) v)
    (hit : r + g2 = r' + f.g) (his : r' ≤ f.j) :
    ∃ t : Failure, t.z = .r40 ∧ t.u = u2 ∧ t.g = g2 ∧ t.R = f.R ∧ t.b = f.b ∧
      L t = L f ∧ K t = K f := by
  obtain ⟨t, z, b, R, -, -, -, u, g, l, k⟩ :=
    transfer f time debt lo2 lo1 lot los hi2 hi1 hit his
  exact ⟨t, z.trans row, u, g, R, b, l, k⟩

#print axioms strict_shift
#print axioms funded_shift
#print axioms comp
#print axioms det
#print axioms split
#print axioms reroute
#print axioms transfer
#print axioms transfer40

/-! ### (4) Certificate: the shallowest aligned pair (n-0c021738eb)

On `R = 1426746333259 + 3*2^101*Z` the invoices `(0,23780171826)` and
`(0,147614900274)` have donors `u1 = 522908061102149452514655 + 2^141*Z` and
`u2 = u1 + 2`. Both arms meet after 140 arm steps with equal odd counts
(68 on the lower arm, 62 on the upper arm), for every `Z`.
Along the first `n` steps the parity of `2^n*a*Z + b` is that of `b`. -/

/-- Run of the shifted shortcut on the constant term, accumulating the odd count. -/
def brun : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, b, h => (b, h)
  | n+1, b, h => if b % 2 = 0 then brun n (3*b/2) (h+1) else brun n ((b+1)/2) h

theorem affine_path (n : ℕ) : ∀ (a Z : ℤ) (b h : ℕ), ∃ c, (brun n b h).2 = h + c ∧
    Path n c (2^n*a*Z + b) (3^c*a*Z + ((brun n b h).1 : ℤ)) := by
  induction n with
  | zero =>
    intro a Z b h
    refine ⟨0, rfl, ?_⟩
    simp only [pow_zero, one_mul, brun]
    exact Path.nil _
  | succ n ih =>
    intro a Z b h
    simp only [brun]
    split_ifs with hb
    · obtain ⟨t, rfl⟩ : ∃ t, b = 2*t := ⟨b/2, by omega⟩
      rw [show 3*(2*t)/2 = 3*t by omega]
      obtain ⟨c, hc, q⟩ := ih (3*a) Z (3*t) (h+1)
      have first : Path 1 1 (2^(n+1)*a*Z + ((2*t:ℕ):ℤ)) (2^n*(3*a)*Z + ((3*t:ℕ):ℤ)) :=
        Path.odd (Path.nil _) (by push_cast; ring)
      have r := comp first q
      refine ⟨1+c, by omega, ?_⟩
      rw [show 1+n = n+1 by omega] at r
      convert r using 1
      ring
    · obtain ⟨t, rfl⟩ : ∃ t, b = 2*t+1 := ⟨b/2, by omega⟩
      rw [show (2*t+1+1)/2 = t+1 by omega]
      obtain ⟨c, hc, q⟩ := ih a Z (t+1) h
      have first : Path 1 0 (2^(n+1)*a*Z + ((2*t+1:ℕ):ℤ)) (2^n*a*Z + ((t+1:ℕ):ℤ)) :=
        Path.even (Path.nil _) (by push_cast; ring)
      have r := comp first q
      refine ⟨c, hc, ?_⟩
      rw [show 1+n = n+1 by omega, Nat.zero_add] at r
      exact r

theorem invoice_low (Z : ℕ) :
    C (522908061102149452514655 + 2^141*Z) =
      W*axis .r40 (1426746333259 + 3*2^101*Z) + 23780171826 := by
  have hW : W = 2^30 := rfl
  have hA : WalletCriticalSampleCheck.A .r40 = 27023769890578 := rfl
  have hS : WalletCriticalSampleCheck.S .r40 = 21134460321792 := rfl
  simp only [C, axis, hW, hA, hS]
  ring

theorem invoice_high (Z : ℕ) :
    C (522908061102149452514655 + 2^141*Z + 2) =
      W*axis .r40 (1426746333259 + 3*2^101*Z) + 147614900274 := by
  have hW : W = 2^30 := rfl
  have hA : WalletCriticalSampleCheck.A .r40 = 27023769890578 := rfl
  have hS : WalletCriticalSampleCheck.S .r40 = 21134460321792 := rfl
  simp only [C, axis, hW, hA, hS]
  ring

theorem lower_run :
    brun 140 (3199029554+3^19*522908061102149452514655) 0 =
      brun 140 (3199029554+3^19*(522908061102149452514655+2)) 0 ∧
    (brun 140 (3199029554+3^19*522908061102149452514655) 0).2 = 68 := by
  decide +kernel

theorem upper_run :
    brun 140 (2332092543642+3^25*522908061102149452514655) 0 =
      brun 140 (2332092543642+3^25*(522908061102149452514655+2)) 0 ∧
    (brun 140 (2332092543642+3^25*522908061102149452514655) 0).2 = 62 := by
  decide +kernel

/-- Both arms of the two donors meet after 140 arm steps with equal counts. -/
theorem aligned_cert (Z : ℕ) :
    (∃ w : ℤ,
      Path 140 68 (3199029554+3^19*((522908061102149452514655 + 2^141*Z : ℕ):ℤ)) w ∧
      Path 140 68 (3199029554+3^19*((522908061102149452514655 + 2^141*Z + 2 : ℕ):ℤ)) w) ∧
    (∃ v : ℤ,
      Path 140 62 (2332092543642+3^25*((522908061102149452514655 + 2^141*Z : ℕ):ℤ)) v ∧
      Path 140 62 (2332092543642+3^25*((522908061102149452514655 + 2^141*Z + 2 : ℕ):ℤ)) v) := by
  obtain ⟨lr, lc⟩ := lower_run
  obtain ⟨ur, uc⟩ := upper_run
  obtain ⟨c1, h1, p1⟩ := affine_path 140 (2*3^19) Z (3199029554+3^19*522908061102149452514655) 0
  obtain ⟨c2, h2, p2⟩ :=
    affine_path 140 (2*3^19) Z (3199029554+3^19*(522908061102149452514655+2)) 0
  obtain ⟨c3, h3, p3⟩ := affine_path 140 (2*3^25) Z (2332092543642+3^25*522908061102149452514655) 0
  obtain ⟨c4, h4, p4⟩ :=
    affine_path 140 (2*3^25) Z (2332092543642+3^25*(522908061102149452514655+2)) 0
  rw [← lr] at h2 p2
  rw [← ur] at h4 p4
  obtain rfl : c1 = 68 := by omega
  obtain rfl : c2 = 68 := by omega
  obtain rfl : c3 = 62 := by omega
  obtain rfl : c4 = 62 := by omega
  refine ⟨⟨3^68*(2*3^19)*(Z:ℤ) + ((brun 140 (3199029554+3^19*522908061102149452514655) 0).1 : ℤ), ?_, ?_⟩,
    ⟨3^62*(2*3^25)*(Z:ℤ) + ((brun 140 (2332092543642+3^25*522908061102149452514655) 0).1 : ℤ), ?_, ?_⟩⟩
  · convert p1 using 1 <;> (push_cast; ring)
  · convert p2 using 1 <;> (push_cast; ring)
  · convert p3 using 1 <;> (push_cast; ring)
  · convert p4 using 1 <;> (push_cast; ring)

#print axioms affine_path
#print axioms invoice_low
#print axioms invoice_high
#print axioms aligned_cert

end CollatzConjecture.Row40FailureTransfer
