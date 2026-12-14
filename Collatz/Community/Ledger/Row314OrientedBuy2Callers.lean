import Collatz.Community.Ledger.Row314MiddleFull32
import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper
import Collatz.Community.Ledger.Row314BinaryJoin

/-! # Ternary-subclass and mixed-orientation two-helper callers (15.0 spec)

Part lean-3f8f524c38d4 (spec n-d10b9bd44a, from n-c4fba9ed7d). The hypotheses of the landed
two-helper purchases `Row314MiddleFull32.buy2` (orientation DD) and
`Row314MiddleCell15TwoHelper.buy2_rev` (orientation XX) are kept verbatim: eligible helpers
`0 < D`, `D % 9 = 1`, `W D < W B` (and the same for `E`), three meetings of shortcut iterates,
and only the original `TriplingAgreementBelowWith W P B` at the caller `B`.

* `buy2_oriented`: one theorem for every orientation `u v : Bool` of the two helpers, where the
  `u`-arm of `D` meets `B`, the `v`-arm of `E` meets `9B-1` and the opposite arms meet.
  `buy2_DD`/`buy2_XX` recover `buy2`/`buy2_rev`; `buy2_DX`/`buy2_XD` are the new
  mixed-orientation callers.
* `subclass_paid`: the ternary-subclass caller. On the subclass `k = r + 3^e m` of an affine
  caller family `B k = b + bs k`, affine helpers `D m = d + ds m` and `E m = f + fs m` in either
  orientation pay every caller of the subclass. The three contacts are exact affine equalities
  `Original54HeightOneBook.pair` (equal iterates at the base and equal slopes after the forced
  powers of two), and affordability is `W (D m) < W (B (r + 3^e m))` for every `m`.
  `subclass_paid_mod` states it for every `k ≡ r (mod 3^e)`, and `unit_of_582` shows the
  subclass condition `D ≡ 82 (mod 576)` gives `D % 9 = 1`.

No density figure is a hypothesis. The gen150 records are not on Principia; each record is an
instance of the hypotheses of `subclass_paid` and must be supplied (and checked) explicitly.
The theorem holds for every `e`, in particular `e ≤ 6`.
-/

namespace CollatzConjecture.Row314OrientedBuy2Callers
open ThreeLowPairRank (Q)
open Original54HeightOneBook (pair)
open Row314BinaryJoin (matchLabels labels)

/-- The `u`-arm of a helper: `D` itself (`false`) or its upper face `9D-1` (`true`). -/
def arm (u : Bool) (x : ℕ) : ℕ := if u then 9*x-1 else x

/-- Slope of the `u`-arm of an affine form with slope `s`. -/
def times (u : Bool) (s : ℕ) : ℕ := if u then 9*s else s

theorem meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hx := labels inv i x
  have hy := labels inv j y
  rw [h] at hx
  exact hx.trans hy.symm

/-- The two arms of an eligible helper cheaper than `B` carry the same label. -/
theorem flip {W : ℕ → ℕ} {P : ℕ → Prop} {B D : ℕ} (u : Bool)
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (below : TriplingAgreementBelowWith W P B) : P (arm u D) ↔ P (arm (!u) D) := by
  have q : P D ↔ P (9 * D - 1) := below D dpos dmod dlt
  cases u
  · exact q
  · exact q.symm

/-- Two-helper purchase in every orientation. -/
theorem buy2_oriented {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ} (u v : Bool)
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] (arm u D))
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] (arm v E))
    (h3 : shortcutStep^[i3] (arm (!u) D) = shortcutStep^[j3] (arm (!v) E))
    (below : TriplingAgreementBelowWith W P B) : Q P B := by
  have p1 := meet inv h1
  have p2 := meet inv h2
  have p3 := meet inv h3
  have qD := flip u dpos dmod dlt below
  have qE := flip v epos emod elt below
  exact p1.trans (qD.trans (p3.trans (qE.symm.trans p2.symm)))

/-- Orientation DD: `Row314MiddleFull32.buy2`. -/
theorem buy2_DD {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ}
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] D)
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] E)
    (h3 : shortcutStep^[i3] (9 * D - 1) = shortcutStep^[j3] (9 * E - 1))
    (below : TriplingAgreementBelowWith W P B) : Q P B :=
  buy2_oriented inv false false dpos dmod dlt epos emod elt h1 h2 h3 below

/-- Orientation XX: `Row314MiddleCell15TwoHelper.buy2_rev`. -/
theorem buy2_XX {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ}
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] (9 * D - 1))
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] (9 * E - 1))
    (h3 : shortcutStep^[i3] D = shortcutStep^[j3] E)
    (below : TriplingAgreementBelowWith W P B) : Q P B :=
  buy2_oriented inv true true dpos dmod dlt epos emod elt h1 h2 h3 below

/-- Mixed orientation DX: `B` meets `D`, `9B-1` meets `9E-1`, and `9D-1` meets `E`. -/
theorem buy2_DX {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ}
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] D)
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] (9 * E - 1))
    (h3 : shortcutStep^[i3] (9 * D - 1) = shortcutStep^[j3] E)
    (below : TriplingAgreementBelowWith W P B) : Q P B :=
  buy2_oriented inv false true dpos dmod dlt epos emod elt h1 h2 h3 below

/-- Mixed orientation XD: `B` meets `9D-1`, `9B-1` meets `E`, and `D` meets `9E-1`. -/
theorem buy2_XD {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ}
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] (9 * D - 1))
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] E)
    (h3 : shortcutStep^[i3] D = shortcutStep^[j3] (9 * E - 1))
    (below : TriplingAgreementBelowWith W P B) : Q P B :=
  buy2_oriented inv true false dpos dmod dlt epos emod elt h1 h2 h3 below

/-- The `u`-arm of an affine form is affine. -/
theorem arm_affine (u : Bool) {a : ℕ} (pos : 0 < a) (s m : ℕ) :
    arm u (a + s*m) = arm u a + times u s * m := by
  cases u
  · rfl
  simp only [arm, times, ite_true]
  rw [Nat.mul_add, ← Nat.mul_assoc]; omega

/-- The subclass condition `D ≡ 82 (mod 576)` makes every helper eligible mod 9. -/
theorem unit_of_582 {D : ℕ} (h : D % 576 = 82) : D % 9 = 1 := by omega

/-- Ternary-subclass caller: affine helpers in orientations `u, v` pay every caller
    `B (r + 3^e m) = b + bs (r + 3^e m)` of the subclass, under its own original `Below`. -/
theorem subclass_paid {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b bs r e d ds f fs i1 j1 i2 j2 i3 j3 : ℕ} (u v : Bool)
    (bpos : 0 < b + bs*r) (dpos : 0 < d) (fpos : 0 < f)
    (dmod : ∀ m, (d + ds*m) % 9 = 1) (fmod : ∀ m, (f + fs*m) % 9 = 1)
    (dlt : ∀ m, W (d + ds*m) < W (b + bs*(r + 3^e*m)))
    (flt : ∀ m, W (f + fs*m) < W (b + bs*(r + 3^e*m)))
    (c1 : pair i1 j1 (b + bs*r) (arm u d) (bs*3^e) (times u ds))
    (c2 : pair i2 j2 (9*(b + bs*r) - 1) (arm v f) (9*(bs*3^e)) (times v fs))
    (c3 : pair i3 j3 (arm (!u) d) (arm (!v) f) (times (!u) ds) (times (!v) fs))
    (m : ℕ) (below : TriplingAgreementBelowWith W P (b + bs*(r + 3^e*m))) :
    Q P (b + bs*(r + 3^e*m)) := by
  have form : b + bs*(r + 3^e*m) = (b + bs*r) + (bs*3^e)*m := by ring
  rw [form] at below ⊢
  have p1 := matchLabels inv c1 m
  have p2 := matchLabels inv c2 m
  have p3 := matchLabels inv c3 m
  rw [← arm_affine u dpos] at p1
  rw [← arm_affine (!u) dpos, ← arm_affine (!v) fpos] at p3
  rw [← arm_affine v fpos] at p2
  have top : 9*((b + bs*r) + (bs*3^e)*m) - 1 = (9*(b + bs*r) - 1) + 9*(bs*3^e)*m := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [← top] at p2
  have qD := flip u (by positivity) (dmod m) (form ▸ dlt m) below
  have qE := flip v (by positivity) (fmod m) (form ▸ flt m) below
  exact p1.trans (qD.trans (p3.trans (qE.symm.trans p2.symm)))

/-- The same for every caller index `k` with `k % 3^e = r`. -/
theorem subclass_paid_mod {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b bs r e d ds f fs i1 j1 i2 j2 i3 j3 : ℕ} (u v : Bool)
    (bpos : 0 < b + bs*r) (dpos : 0 < d) (fpos : 0 < f)
    (dmod : ∀ m, (d + ds*m) % 9 = 1) (fmod : ∀ m, (f + fs*m) % 9 = 1)
    (dlt : ∀ m, W (d + ds*m) < W (b + bs*(r + 3^e*m)))
    (flt : ∀ m, W (f + fs*m) < W (b + bs*(r + 3^e*m)))
    (c1 : pair i1 j1 (b + bs*r) (arm u d) (bs*3^e) (times u ds))
    (c2 : pair i2 j2 (9*(b + bs*r) - 1) (arm v f) (9*(bs*3^e)) (times v fs))
    (c3 : pair i3 j3 (arm (!u) d) (arm (!v) f) (times (!u) ds) (times (!v) fs))
    (k : ℕ) (hk : k % 3^e = r) (below : TriplingAgreementBelowWith W P (b + bs*k)) :
    Q P (b + bs*k) := by
  have split : k = r + 3^e*(k / 3^e) := by
    have := Nat.mod_add_div k (3^e)
    omega
  rw [split] at below ⊢
  exact subclass_paid inv u v bpos dpos fpos dmod fmod dlt flt c1 c2 c3 (k / 3^e) below

#print axioms buy2_oriented
#print axioms buy2_DX
#print axioms buy2_XD
#print axioms subclass_paid
#print axioms subclass_paid_mod
end CollatzConjecture.Row314OrientedBuy2Callers
