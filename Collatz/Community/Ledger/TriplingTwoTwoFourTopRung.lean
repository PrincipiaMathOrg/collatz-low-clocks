import Collatz.Community.Ledger.TriplingReceiverLadders

/-! # Profile (2;2,4) near its mixed point: the v side is one top rung

Write a (2;2,4) parent as `B = 4*u` with `81*u = 1+4*v`, and write `v+1 = 3*2^h*m`.
Then `27*u+1 = 2^(h+2)*m` (`parent_identity`), and `v = 2^h*(3*m)-1` is level `h` of the
`-1` tower over `3*m`. Large `h` is the binary neighbourhood of the mixed point `v → -1`.

* `u_arm`: when `2^16 ∣ 27*u+1` (that is `h ≥ 14`), `u = 9709+65536*k` and the ordinary word
  `OHHOHOOHOHOHOHOH` joins `u` to `973+6561*k`, which lies below `4*u/38`. No gate is bought.
* `rung`: `TriplingReceiverLadders.minus_one_return` lowers a tower level `l ≥ 16` by four.
  Over the base `Q` its two helpers are `9*2^(l+1)*Q-8` and `3^9*2^(l-10)*Q-8`.
* `window`: at a (2;2,4) parent both helpers of the rung at level `l` lie below `4*u` whenever
  `l+7 ≤ h`; `window_sharp`: at `l+6 = h` the second helper is not below `4*u`.
* `of_top_rung`: under the ORIGINAL `Below` at `4*u`, the 38-interval at the wallet `V (4*u)`,
  and the rung prices for every level `l ≤ h-s`, the comparison `P u ↔ P v` for every parent
  with `h ≥ 23` follows from the single top comparison `P v ↔ P (2^(h-s)*(3*m)-1)`.
  `of_top_rung_free` is the case `s = 7` when every helper costs at most its face value.

The top comparison is NOT proved here; it is the open link. At the mixed point `v → -1` it leaves
the trapped tower block of `v`, which `TriplingPositiveGermComparison.no_comparison` excludes for
every finite comparison at face prices. -/

namespace CollatzConjecture.TriplingTwoTwoFourTopRung
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 100000

private theorem u_word :
    follow (fun _ => false) (9709,65536) (digits "OHHOHOOHOHOHOHOH") = some (973,6561) := by
  decide +kernel

/-- The parent identity of the profile (2;2,4) in tower coordinates. -/
theorem parent_identity {u v h m : ℕ} (shape : 81*u = 1+4*v) (tower : v+1 = 3*2^h*m) :
    27*u+1 = 2^(h+2)*m := by
  have e : 2^(h+2)*m = 4*(2^h*m) := by ring
  have e' : 3*2^h*m = 3*(2^h*m) := by ring
  rw [e]
  rw [e'] at tower
  omega

/-- The lower arm: one fixed ordinary word, no gate. -/
theorem u_arm {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (9709+65536*k) ↔ P (973+6561*k) := by
  have h := walk_label hp (afford:=fun _ => false) (k:=k) (by intros; contradiction)
    (digits "OHHOHOOHOHOHOHOH") (9709,65536) (973,6561) u_word
  simpa only [value] using h

/-- One application of `minus_one_return` at tower level `l` over the base `Q`. -/
theorem rung {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) {l Q : ℕ} (hl : 16 ≤ l) (hQ : 0 < Q)
    (fee1 : V (9*2^(l+1)*Q-8) < V B) (fee2 : V (3^9*2^(l-10)*Q-8) < V B) :
    P (2^l*Q-1) ↔ P (2^(l-4)*Q-1) := by
  obtain ⟨i, rfl⟩ : ∃ i, l = i+16 := ⟨l-16, by omega⟩
  have hpos : 0 < 2^i*Q := Nat.mul_pos (pow_pos (by decide) i) hQ
  obtain ⟨j, hj⟩ : ∃ j, 2^i*Q = j+1 := ⟨2^i*Q-1, by omega⟩
  have a1 : 9*2^(i+16+1)*Q-8 = 1179640+1179648*j := by
    have e : 9*2^(i+16+1)*Q = 1179648*(2^i*Q) := by ring
    rw [e, hj]; omega
  have a2 : 3^9*2^(i+16-10)*Q-8 = 1259704+1259712*j := by
    have e : 3^9*2^(i+16-10)*Q = 1259712*(2^i*Q) := by
      rw [show i+16-10 = i+6 by omega]; ring
    rw [e, hj]; omega
  have b1 : 2^(i+16)*Q-1 = 65535+65536*j := by
    have e : 2^(i+16)*Q = 65536*(2^i*Q) := by ring
    rw [e, hj]; omega
  have b2 : 2^(i+16-4)*Q-1 = 4095+4096*j := by
    have e : 2^(i+16-4)*Q = 4096*(2^i*Q) := by
      rw [show i+16-4 = i+12 by omega]; ring
    rw [e, hj]; omega
  rw [a1] at fee1
  rw [a2] at fee2
  rw [b1, b2]
  exact TriplingReceiverLadders.minus_one_return hp below j fee1 fee2

/-- `k` rungs lower the tower from level `l0+4*k` to level `l0`, under one original `Below`. -/
theorem ladder {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) {Q : ℕ} (hQ : 0 < Q)
    (l0 : ℕ) (h0 : 12 ≤ l0) (k : ℕ)
    (fees : ∀ i, i < k →
      V (9*2^(l0+4*i+4+1)*Q-8) < V B ∧ V (3^9*2^(l0+4*i+4-10)*Q-8) < V B) :
    P (2^(l0+4*k)*Q-1) ↔ P (2^l0*Q-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have top := rung hp below (l := l0+4*k+4) (by omega) hQ
      (fees k (by omega)).1 (fees k (by omega)).2
    rw [show l0+4*k+4-4 = l0+4*k by omega] at top
    rw [show l0+4*(k+1) = l0+4*k+4 by ring]
    exact top.trans (ih (fun i hi => fees i (by omega)))

/-- At a (2;2,4) parent both helpers of the rung at level `l` are below `4*u` once `l+7 ≤ h`. -/
theorem window {u h m l : ℕ} (hu : 27*u+1 = 2^(h+2)*m) (hm : 0 < m)
    (hl : 16 ≤ l) (hh : l+7 ≤ h) :
    9*2^(l+1)*(3*m)-8 < 4*u ∧ 3^9*2^(l-10)*(3*m)-8 < 4*u := by
  obtain ⟨i, rfl⟩ : ∃ i, l = i+16 := ⟨l-16, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, h = i+16+7+j := ⟨h-(i+16+7), by omega⟩
  have X0 : 0 < 2^i*m := Nat.mul_pos (pow_pos (by decide) i) hm
  have Z : 2^i*m ≤ 2^i*m*2^j := Nat.le_mul_of_pos_right _ (pow_pos (by decide) j)
  have e0 : 2^(i+16+7+j+2)*m = 33554432*(2^i*m*2^j) := by ring
  have e1 : 9*2^(i+16+1)*(3*m) = 3538944*(2^i*m) := by ring
  have e2 : 3^9*2^(i+16-10)*(3*m) = 3779136*(2^i*m) := by
    rw [show i+16-10 = i+6 by omega]; ring
  rw [e0] at hu
  rw [e1, e2]
  constructor <;> omega

/-- The window is sharp: six levels below the top, the second helper is not below `4*u`. -/
theorem window_sharp {u h m l : ℕ} (hu : 27*u+1 = 2^(h+2)*m) (hm : 0 < m)
    (hl : 16 ≤ l) (hh : l+6 = h) :
    4*u ≤ 3^9*2^(l-10)*(3*m)-8 := by
  obtain ⟨i, rfl⟩ : ∃ i, l = i+16 := ⟨l-16, by omega⟩
  subst hh
  have X0 : 0 < 2^i*m := Nat.mul_pos (pow_pos (by decide) i) hm
  have e0 : 2^(i+16+6+2)*m = 16777216*(2^i*m) := by ring
  have e2 : 3^9*2^(i+16-10)*(3*m) = 3779136*(2^i*m) := by
    rw [show i+16-10 = i+6 by omega]; ring
  rw [e0] at hu
  rw [e2]
  omega

/-- The bottom of the ladder lies in the 38-interval of the parent. -/
theorem bottom {u h m l : ℕ} (hu : 27*u+1 = 2^(h+2)*m) (hm : 0 < m)
    (hl : l ≤ 15) (hh : 23 ≤ h) :
    38*(2^l*(3*m)-1) < 4*u := by
  obtain ⟨j, rfl⟩ : ∃ j, h = l+8+j := ⟨h-(l+8), by omega⟩
  have X0 : 0 < 2^l*m := Nat.mul_pos (pow_pos (by decide) l) hm
  have Z : 2^l*m ≤ 2^l*m*2^j := Nat.le_mul_of_pos_right _ (pow_pos (by decide) j)
  have e0 : 2^(l+8+j+2)*m = 1024*(2^l*m*2^j) := by ring
  have e1 : 2^l*(3*m) = 3*(2^l*m) := by ring
  rw [e0] at hu
  rw [e1]
  omega

private theorem split4 {h s : ℕ} (hs : s+12 ≤ h) :
    ∃ k l0, 12 ≤ l0 ∧ l0 ≤ 15 ∧ h-s = l0+4*k :=
  ⟨(h-s-12)/4, 12+(h-s-12)%4, by omega, by omega, by omega⟩

private theorem fee_range {h s l0 k i : ℕ} (hl0 : 12 ≤ l0) (hsplit : h-s = l0+4*k)
    (hs : s+12 ≤ h) (hi : i < k) : 16 ≤ l0+4*i+4 ∧ l0+4*i+4+s ≤ h := by
  omega

private theorem shift16 {h : ℕ} (hh : 14 ≤ h) : h+2 = (h-14)+16 := by
  omega

/-- The lower arm of a (2;2,4) parent with `2^16 ∣ 27*u+1` lies in the 38-interval. -/
theorem u_side {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u K : ℕ} (hu : 27*u+1 = 65536*K) (wallet : 4*u ≤ V (4*u))
    (interval : ∀ n, 0 < n → 38*n < V (4*u) → (P n ↔ P 1)) :
    P u ↔ P 1 := by
  have hr : K % 27 = 4 := by omega
  have hk : u = 9709+65536*(K/27) := by omega
  have a := u_arm hp (K/27)
  rw [← hk] at a
  have small : 38*(973+6561*(K/27)) < V (4*u) := by omega
  exact a.trans (interval _ (by omega) small)

/-- The v side of (2;2,4) near `v → -1`, for every parent with `h ≥ 23` and every ternary
cofactor, reduces to ONE top comparison `P v ↔ P (2^(h-s)*(3*m)-1)` under the original `Below`
at `4*u`. The lower arm needs no gate; the rest of the tower is paid by `minus_one_return`. -/
theorem of_top_rung {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v h m s : ℕ} (shape : 81*u = 1+4*v) (tower : v+1 = 3*2^h*m) (hm : 0 < m)
    (hh : 23 ≤ h) (hs : s+12 ≤ h)
    (below : TriplingAgreementBelowWith V P (4*u))
    (wallet : 4*u ≤ V (4*u))
    (interval : ∀ n, 0 < n → 38*n < V (4*u) → (P n ↔ P 1))
    (fees : ∀ l, 16 ≤ l → l+s ≤ h →
      V (9*2^(l+1)*(3*m)-8) < V (4*u) ∧ V (3^9*2^(l-10)*(3*m)-8) < V (4*u))
    (top : P v ↔ P (2^(h-s)*(3*m)-1)) :
    P u ↔ P v := by
  have hu := parent_identity shape tower
  have hK : 27*u+1 = 65536*(2^(h-14)*m) := by
    rw [hu, shift16 (le_trans (by decide : (14:ℕ) ≤ 23) hh), pow_add]; ring
  have us := u_side hp hK wallet interval
  obtain ⟨k, l0, hl0, hl0', hsplit⟩ := split4 hs
  have Q0 : 0 < 3*m := Nat.mul_pos (by decide) hm
  have lad := ladder hp below Q0 l0 hl0 k
    (fun i hi => fees (l0+4*i+4) (fee_range hl0 hsplit hs hi).1 (fee_range hl0 hsplit hs hi).2)
  rw [← hsplit] at lad
  have endpt : 38*(2^l0*(3*m)-1) < V (4*u) :=
    lt_of_lt_of_le (bottom hu hm hl0' hh) wallet
  have big : 3 ≤ 2^l0*(3*m) :=
    le_trans (Nat.le_mul_of_pos_right 3 hm) (Nat.le_mul_of_pos_left _ (pow_pos (by decide) l0))
  have pos : 0 < 2^l0*(3*m)-1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : (1:ℕ) < 3) big)
  exact us.trans (top.trans (lad.trans (interval _ pos endpt))).symm

/-- The case `s = 7` when every rung helper costs at most its face value. -/
theorem of_top_rung_free {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v h m : ℕ} (shape : 81*u = 1+4*v) (tower : v+1 = 3*2^h*m) (hm : 0 < m)
    (hh : 23 ≤ h)
    (below : TriplingAgreementBelowWith V P (4*u))
    (wallet : 4*u ≤ V (4*u))
    (interval : ∀ n, 0 < n → 38*n < V (4*u) → (P n ↔ P 1))
    (helpers : ∀ l, 16 ≤ l → l+7 ≤ h →
      V (9*2^(l+1)*(3*m)-8) ≤ 9*2^(l+1)*(3*m)-8 ∧
      V (3^9*2^(l-10)*(3*m)-8) ≤ 3^9*2^(l-10)*(3*m)-8)
    (top : P v ↔ P (2^(h-7)*(3*m)-1)) :
    P u ↔ P v := by
  have hu := parent_identity shape tower
  refine of_top_rung hp shape tower hm hh (le_trans (by decide : (7:ℕ)+12 ≤ 23) hh)
    below wallet interval ?_ top
  intro l hl hls
  obtain ⟨w1, w2⟩ := window hu hm hl hls
  obtain ⟨c1, c2⟩ := helpers l hl hls
  exact ⟨lt_of_le_of_lt c1 (lt_of_lt_of_le w1 wallet),
    lt_of_le_of_lt c2 (lt_of_lt_of_le w2 wallet)⟩

#print axioms u_arm
#print axioms rung
#print axioms ladder
#print axioms window
#print axioms window_sharp
#print axioms bottom
#print axioms u_side
#print axioms of_top_rung
#print axioms of_top_rung_free
end CollatzConjecture.TriplingTwoTwoFourTopRung
