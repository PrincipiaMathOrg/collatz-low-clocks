import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift

/-!
# Literal M35: the alternate −2 gate and three short high-tail returns

Formalizes the certificates of findings n-a7df641578 (@williamblount; replay archive
n-fce206e1b2) at the literal M35 marks `TriplingThirtyFiveAffineShift.marks`, under the
original Below and the `38r` wallet:

* `gate`: `r ≡ 7 (mod 24)` ⊢ `P(54r+31) ↔ P(6r+4)` (route `DROUOR`);
* `phaseZero`: `h = v₂(r+1) ≥ 141`, phase 0, `r ≡ 4 (mod 9)` ⊢ `P(54r+31) ↔ P((8r−5)/9)`;
* `phaseOne`: `h ≥ 141`, phase 1, `r ≡ 73` or `28 (mod 81)` ⊢ `P(54r+31) ↔ P((3r−1)/4)`;
* `twentyFive`: `r ≡ 25 (mod 81)`, `r ≡ 7 (mod 8)` ⊢ `P(54r+31) ↔ P((8r+7)/9)`;
* `endpoints`: the three endpoints are positive and strictly below `r`.

Every helper is paid by the same `B` through `Prices marks V`. Nonsingular selected fork moves
are written as plain shortcut words; the singular `L` moves (odd cofactor `3m` with the
physical height) use `fork_left`, the selected branch of `TriplingTowerForkRoute.tower_fork`.
-/

namespace CollatzConjecture.TriplingM35AlternateGate
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := by rw [Nat.even_iff]; omega
  simpa [shortcutStep, e] using hp (2*n)

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x%2=1) (eqn : 2*y=3*x+1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x=y := by rw [shortcutStep, ite_eq_right odd]; omega
  simpa [step] using hp x

private theorem fork_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (4*m+2) ↔ P (12*m+8) := by
  have a := double_label hp (2*m+1)
  have b := odd_label hp (x:=2*m+1) (y:=3*m+2) (by omega) (by omega)
  have c := double_label hp (2*(3*m+2))
  have d := double_label hp (3*m+2)
  rw [show 4*m+2=2*(2*m+1) by ring, show 12*m+8=2*(2*(3*m+2)) by ring]
  exact a.trans (b.trans (d.symm.trans c.symm))

/-- **The physical left branch of the tower fork.** If `x+1 = 2^(M+1) t` with `t` odd and
`3^M t ≡ 3 (mod 4)`, then `P x ↔ P ((x−1)/2)`. This is the selected branch of
`TriplingTowerForkRoute.tower_fork`, stated for a height `M` that need not be fixed. -/
theorem fork_left {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x M t : ℕ}
    (hx : x + 1 = 2 ^ (M + 1) * t) (ht : t % 2 = 1) (hsel : 3 ^ M * t % 4 = 3) :
    P x ↔ P ((x - 1) / 2) := by
  have tpos : 0 < t := by omega
  have l1 := iter_label hp (adaptive_odd_shift (M + 1) t tpos)
  have l0 := iter_label hp (adaptive_odd_shift M t tpos)
  rw [show 2 ^ (M + 1) * t = 2 * (2 ^ M * t) by ring,
    show 3 ^ (M + 1) * t = 3 * (3 ^ M * t) by ring] at l1
  rw [show 2 ^ (M + 1) * t = 2 * (2 ^ M * t) by ring] at hx
  have c := fork_core hp (3 ^ M * t / 4)
  generalize 3 ^ M * t = q at *
  generalize 2 ^ M * t = A at *
  rw [show 4 * (q / 4) + 2 = q - 1 by omega, show 12 * (q / 4) + 8 = 3 * q - 1 by omega] at c
  rw [show x = 2 * A - 1 by omega, show (2 * A - 1 - 1) / 2 = A - 1 by omega]
  exact l1.trans (c.symm.trans l0.symm)

private theorem walk {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B A S k : ℕ} (budget : A + S * k ≤ V B)
    (below : TriplingAgreementBelowWith V P B) {x y : Form} {w : String}
    (h : follow (pay marks A S) x (digits w) = some y) : P (value x k) ↔ P (value y k) :=
  g_label hp prices budget below h

private theorem c_gate :
    follow (pay marks 266 912) (409,1296) (digits "DROOHODDIR") = some (46,144) := by
  decide +kernel

private theorem c_zeroA :
    follow (pay marks 423714158772081839689178647180318868613627866 953356857237184139300651956155717454380662784) (602120120360326824821464393361505760661471209,1354770270810735355848294885063387961488310272) (digits "DROOHODDIRH") = some (33451117797795934712303577408972542258970623,75265015045040853102683049170188220082683904) := by
  decide +kernel

private theorem c_zeroB :
    follow (pay marks 423714158772081839689178647180318868613627866 953356857237184139300651956155717454380662784) (16725558898897967356151788704486271129485311,37632507522520426551341524585094110041341952) (digits "IDII") = some (9911442310458054729571430343399271780435739,22300745198530623141535718272648361505980416) := by
  decide +kernel

private theorem c_one73 :
    follow (pay marks 5508284064037063915959322413344145291977162714 8580211715134657253705867605401457089425965056) (7827561564684248722679037113699574888599125993,12192932437296618202634653965570491653394792448) (digits "DROOHODDIRDIDIIGHOHOHHIDHOHHIDH") = some (217432265685673575629973253158321524683309055,338692567702683838962073721265846990372077568) := by
  decide +kernel

private theorem c_one28 :
    follow (pay marks 1694856635088327358756714588721275474454511578 8580211715134657253705867605401457089425965056) (2408480481441307299285857573446023042645884905,12192932437296618202634653965570491653394792448) (digits "DROOHODDIRDIDIIDGOHHHOHHIDHOHHIDH") = some (66902235595591869424607154817945084517941247,338692567702683838962073721265846990372077568) := by
  decide +kernel

private theorem c_q25 :
    follow (pay marks 19418 24624) (27625,34992) (digits "DRDIDROOHODDIRH") = some (455,576) := by
  decide +kernel

/-! Linear identities on the parameter `k`, kept apart from the large contexts. -/

private theorem a_gate (k : ℕ) :
    54 * (7 + 24 * k) + 31 = 409 + 1296 * k ∧ 6 * (7 + 24 * k) + 4 = 46 + 144 * k :=
  ⟨by omega, by omega⟩

private theorem a_zero (k : ℕ) :
    54 * (11150372599265311570767859136324180752990207 + 25088338348346951034227683056729406694227968 * k) + 31 = 602120120360326824821464393361505760661471209 + 1354770270810735355848294885063387961488310272 * k ∧
    3 * (11150372599265311570767859136324180752990207 + 25088338348346951034227683056729406694227968 * k) + 2 = 33451117797795934712303577408972542258970623 + 75265015045040853102683049170188220082683904 * k ∧
    (33451117797795934712303577408972542258970623 + 75265015045040853102683049170188220082683904 * k - 1) / 2 = 16725558898897967356151788704486271129485311 + 37632507522520426551341524585094110041341952 * k ∧
    (8 * (11150372599265311570767859136324180752990207 + 25088338348346951034227683056729406694227968 * k) - 5) / 9 = 9911442310458054729571430343399271780435739 + 22300745198530623141535718272648361505980416 * k :=
  ⟨by omega, by omega, by omega, by omega⟩

private theorem a_one73 (k : ℕ) :
    54 * (144954843790449050419982168772214349788872703 + 225795045135122559308049147510564660248051712 * k) + 31 = 7827561564684248722679037113699574888599125993 + 12192932437296618202634653965570491653394792448 * k ∧ (3 * (144954843790449050419982168772214349788872703 + 225795045135122559308049147510564660248051712 * k) + 1) / 2 = 217432265685673575629973253158321524683309055 + 338692567702683838962073721265846990372077568 * k :=
  ⟨by omega, by omega⟩

private theorem a_one28 (k : ℕ) :
    54 * (44601490397061246283071436545296723011960831 + 225795045135122559308049147510564660248051712 * k) + 31 = 2408480481441307299285857573446023042645884905 + 12192932437296618202634653965570491653394792448 * k ∧ (3 * (44601490397061246283071436545296723011960831 + 225795045135122559308049147510564660248051712 * k) + 1) / 2 = 66902235595591869424607154817945084517941247 + 338692567702683838962073721265846990372077568 * k :=
  ⟨by omega, by omega⟩

private theorem a_q25 (k : ℕ) :
    54 * (511 + 648 * k) + 31 = 27625 + 34992 * k ∧ (8 * (511 + 648 * k) + 7) / 9 = 455 + 576 * k :=
  ⟨by omega, by omega⟩

private theorem r_zero {r k : ℕ} (d : r + 1 = 2 ^ 141 * (4 + 9 * k)) : r = 11150372599265311570767859136324180752990207 + 25088338348346951034227683056729406694227968 * k := by
  norm_num at d; omega

private theorem r_one73 {r k : ℕ} (d : r + 1 = 2 ^ 141 * (52 + 81 * k)) : r = 144954843790449050419982168772214349788872703 + 225795045135122559308049147510564660248051712 * k := by
  norm_num at d; omega

private theorem r_one28 {r k : ℕ} (d : r + 1 = 2 ^ 141 * (16 + 81 * k)) : r = 44601490397061246283071436545296723011960831 + 225795045135122559308049147510564660248051712 * k := by
  norm_num at d; omega

/-- **Uniform alternate −2 contact.** For `r ≡ 7 (mod 24)`, original Below and the `38r`
wallet at the literal M35 prices, `P(54r+31) ↔ P(6r+4)`. The route is `DROUOR` of
n-a7df641578, with the selected nonsingular `U` at `18r+11` and the next `O` written as plain
shortcut steps `OHODDI`: `D R O OHODDI R`. Paid helpers: `12r+7` and `6r+4`. -/
theorem gate {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hr : r % 24 = 7) (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P (6 * r + 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 7 + 24 * k := ⟨r / 24, by omega⟩
  have h := walk hp prices (k := k) (by clear * - budget; omega) below c_gate
  simp only [value] at h
  obtain ⟨e1, e2⟩ := a_gate k
  rw [e1, e2]
  exact h

/-- **Phase 0, `r ≡ 4 (mod 9)`.** With `r+1 = 2^h m`, `m` odd, `h ≥ 141` and
`3^(h−1) m ≡ 1 (mod 4)`: the word `DROUORHLIDII` returns `(8r−5)/9`. The `L` at the
singular center `3r+2` is the physical tower-fork branch (`fork_left`, cofactor `3m`). -/
theorem phaseZero {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r h m : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hr : r + 1 = 2 ^ h * m) (hh : 141 ≤ h) (hm : m % 2 = 1)
    (phase : 3 ^ (h - 1) * m % 4 = 1) (r9 : r % 9 = 4) (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P ((8 * r - 5) / 9) := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 141 := ⟨h - 141, by omega⟩
  rw [show H + 141 - 1 = H + 140 by omega] at phase
  have sel : 3 ^ (H + 140) * (3 * m) % 4 = 3 := by
    rw [show 3 ^ (H + 140) * (3 * m) = 3 * (3 ^ (H + 140) * m) by ring, Nat.mul_mod, phase]
  have hx : 3 * r + 2 + 1 = 2 ^ (H + 140 + 1) * (3 * m) := by
    rw [show 2 ^ (H + 140 + 1) * (3 * m) = 3 * (2 ^ (H + 141) * m) by ring, ← hr]; ring
  have L := fork_left hp hx (by omega) sel
  have d : r + 1 = 2 ^ 141 * (2 ^ H * m) := by rw [hr]; ring
  generalize 2 ^ H * m = q at d
  have h9 : (2 ^ 141 * q) % 9 = (r + 1) % 9 := by rw [d]
  rw [Nat.mul_mod, show 2 ^ 141 % 9 = 8 by norm_num] at h9
  obtain ⟨k, rfl⟩ : ∃ k, q = 4 + 9 * k := ⟨q / 9, by clear * - h9 r9; omega⟩
  obtain rfl := r_zero d
  have h1 := walk hp prices (k := k) (by clear * - budget; omega) below c_zeroA
  have h2 := walk hp prices (k := k) (by clear * - budget; omega) below c_zeroB
  simp only [value] at h1 h2
  obtain ⟨e1, e2, e3, e4⟩ := a_zero k
  rw [e2, e3] at L
  rw [e1, e4]
  exact h1.trans (L.trans h2)

private theorem phaseOne_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {r H m : ℕ} (hr : r + 1 = 2 ^ (H + 141) * m) (hm : m % 2 = 1)
    (phase : 3 ^ (H + 140) * m % 4 = 3) :
    P ((3 * r + 1) / 2) ↔ P ((3 * r - 1) / 4) := by
  have sel : 3 ^ (H + 139) * (3 * m) % 4 = 3 := by
    rw [show 3 ^ (H + 139) * (3 * m) = 3 ^ (H + 140) * m by ring, phase]
  have e : r + 1 = 2 * (2 ^ (H + 140) * m) := by rw [hr]; ring
  have hx : (3 * r + 1) / 2 + 1 = 2 ^ (H + 139 + 1) * (3 * m) := by
    rw [show 2 ^ (H + 139 + 1) * (3 * m) = 3 * (2 ^ (H + 140) * m) by ring]
    generalize 2 ^ (H + 140) * m = p at e ⊢
    clear * - e
    omega
  have L := fork_left hp hx (by omega) sel
  rw [show ((3 * r + 1) / 2 - 1) / 2 = (3 * r - 1) / 4 by omega] at L
  exact L

/-- **Phase 1, `r ≡ 73` or `28 (mod 81)`.** With `r+1 = 2^h m`, `m` odd, `h ≥ 141` and
`3^(h−1) m ≡ 3 (mod 4)`: `DROUORDIDIIGHOHLHLHL` (at 73) and `DROUORDIDIIDGOHHHLHLHL` (at 28)
return `(3r−1)/4`. The first two `L` are nonsingular (plain words `OHHID`); the last is the
physical branch at `(3r+1)/2` (cofactor `3m`, `fork_left`). -/
theorem phaseOne {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r h m : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hr : r + 1 = 2 ^ h * m) (hh : 141 ≤ h) (hm : m % 2 = 1)
    (phase : 3 ^ (h - 1) * m % 4 = 3) (r81 : r % 81 = 73 ∨ r % 81 = 28)
    (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P ((3 * r - 1) / 4) := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 141 := ⟨h - 141, by omega⟩
  rw [show H + 141 - 1 = H + 140 by omega] at phase
  have L := phaseOne_core hp hr hm phase
  have d : r + 1 = 2 ^ 141 * (2 ^ H * m) := by rw [hr]; ring
  generalize 2 ^ H * m = q at d
  refine Iff.trans ?_ L
  have h81 : (2 ^ 141 * q) % 81 = (r + 1) % 81 := by rw [d]
  rw [Nat.mul_mod, show 2 ^ 141 % 81 = 17 by norm_num] at h81
  rcases r81 with r81 | r81
  · obtain ⟨k, rfl⟩ : ∃ k, q = 52 + 81 * k := ⟨q / 81, by clear * - h81 r81; omega⟩
    obtain rfl := r_one73 d
    have h1 := walk hp prices (k := k) (by clear * - budget; omega) below c_one73
    simp only [value] at h1
    obtain ⟨e1, e2⟩ := a_one73 k
    rw [e1, e2]
    exact h1
  · obtain ⟨k, rfl⟩ : ∃ k, q = 16 + 81 * k := ⟨q / 81, by clear * - h81 r81; omega⟩
    obtain rfl := r_one28 d
    have h1 := walk hp prices (k := k) (by clear * - budget; omega) below c_one28
    simp only [value] at h1
    obtain ⟨e1, e2⟩ := a_one28 k
    rw [e1, e2]
    exact h1

/-- **`r ≡ 25 (mod 81)`, either phase.** For every `r ≡ 7 (mod 8)` (no height condition):
`DRDIDROUORH` returns `(8r+7)/9`, paying `12r+7`, `(32r+19)/9` and `(16r+14)/9`; the selected
`U` at `(16r+11)/3` is nonsingular (plain word `OHODDI` for `U O`). -/
theorem twentyFive {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r : ℕ} (below : TriplingAgreementBelowWith V P B)
    (r81 : r % 81 = 25) (r8 : r % 8 = 7) (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P ((8 * r + 7) / 9) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 511 + 648 * k := ⟨r / 648, by omega⟩
  have h := walk hp prices (k := k) (by clear * - budget; omega) below c_q25
  simp only [value] at h
  obtain ⟨e1, e2⟩ := a_q25 k
  rw [e1, e2]
  exact h

/-- The three high-tail endpoints are positive and strictly below `r`. -/
theorem endpoints (r : ℕ) :
    (r % 9 = 4 → 0 < (8 * r - 5) / 9 ∧ (8 * r - 5) / 9 < r) ∧
    (r % 81 = 73 ∨ r % 81 = 28 → 0 < (3 * r - 1) / 4 ∧ (3 * r - 1) / 4 < r) ∧
    (r % 81 = 25 → 0 < (8 * r + 7) / 9 ∧ (8 * r + 7) / 9 < r) :=
  ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩

#print axioms fork_left
#print axioms gate
#print axioms phaseZero
#print axioms phaseOne
#print axioms twentyFive
#print axioms endpoints
end CollatzConjecture.TriplingM35AlternateGate
