import Collatz.Community.Ledger.TriplingMersenneCofactorPurchase

/-!
# The complementary odd-cofactor subclass `W ≡ 185 (mod 256)`

Lean part lean-9bb6729005bc (asked for by @adriendeliege). The landed
`TriplingProfile214MersennePurchase.cofactor_purchase` needs
`W = 3^(j-4) u ≡ 3 (mod 4)`, where it uses `crest_companion` (`X ≡ 2 mod 4`). Here
`W ≡ 185 (mod 256)` (so `W ≡ 1 mod 4`). Then `X = W - 1 = 4v` with `v = 46 + 64k`, and a
free ordinary bridge gives `P X ↔ P (3X + 2)`:
`X → 2v → v`, `3X + 2 = 12v + 2 → 6v + 1 → 9v + 2`, and
`T^6 v = 20 + 27k = T^6 (9v + 2)`.
The rest of the purchase walk is the landed one, unchanged.
-/

namespace CollatzConjecture.TriplingProfile214MersennePurchase185
open TriplingProfile214CompensatedReceiver TriplingProfile214MersennePurchase

private theorem step_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

private theorem lab {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (h : shortcutStep a = b) : P a ↔ P b := h ▸ hp a

/-- **The free bridge.** For `X ≡ 184 (mod 256)`, `P X ↔ P (3X + 2)` for every
shortcut-invariant `P`: both sides reach `20 + 27k` (`k = X / 256`) in eight steps. -/
theorem companion184 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (X : ℕ)
    (hX : X % 256 = 184) : P X ↔ P (3 * X + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, X = 184 + 256 * k := ⟨X / 256, by omega⟩
  have s : ∀ a b : ℕ, shortcutStep a = b → (P a ↔ P b) := fun a b h => lab hp h
  have st : ∀ a b : ℕ, (if a % 2 = 0 then a / 2 else (3 * a + 1) / 2) = b →
      (P a ↔ P b) := fun a b h => s a b (by rw [step_mod]; exact h)
  have l1 := st (184 + 256 * k) (92 + 128 * k) (by split <;> omega)
  have l2 := st (92 + 128 * k) (46 + 64 * k) (by split <;> omega)
  have l3 := st (46 + 64 * k) (23 + 32 * k) (by split <;> omega)
  have l4 := st (23 + 32 * k) (35 + 48 * k) (by split <;> omega)
  have l5 := st (35 + 48 * k) (53 + 72 * k) (by split <;> omega)
  have l6 := st (53 + 72 * k) (80 + 108 * k) (by split <;> omega)
  have l7 := st (80 + 108 * k) (40 + 54 * k) (by split <;> omega)
  have l8 := st (40 + 54 * k) (20 + 27 * k) (by split <;> omega)
  have r1 := st (554 + 768 * k) (277 + 384 * k) (by split <;> omega)
  have r2 := st (277 + 384 * k) (416 + 576 * k) (by split <;> omega)
  have r3 := st (416 + 576 * k) (208 + 288 * k) (by split <;> omega)
  have r4 := st (208 + 288 * k) (104 + 144 * k) (by split <;> omega)
  have r5 := st (104 + 144 * k) (52 + 72 * k) (by split <;> omega)
  have r6 := st (52 + 72 * k) (26 + 36 * k) (by split <;> omega)
  have r7 := st (26 + 36 * k) (13 + 18 * k) (by split <;> omega)
  have r8 := st (13 + 18 * k) (20 + 27 * k) (by split <;> omega)
  rw [show 3 * (184 + 256 * k) + 2 = 554 + 768 * k by ring]
  exact l1.trans <| l2.trans <| l3.trans <| l4.trans <| l5.trans <| l6.trans <| l7.trans <|
    l8.trans <| (r1.trans <| r2.trans <| r3.trans <| r4.trans <| r5.trans <| r6.trans <|
    r7.trans r8).symm

/-- The tower bridge on the subclass `3^n u ≡ 185 (mod 256)`. -/
theorem cofactor_tower_bridge185 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n u : ℕ) (hu : 0 < u) (phase : 3^n*u%256=185) :
    P (2^n*u-1) ↔ P (2^(n+1)*u-1) := by
  have L := TriplingProfile214LowFive.ordinary_of_hp hp
  have middle := companion184 hp (3^n*u-1) (by omega)
  have last : 3*(3^n*u-1)+2=3^(n+1)*u-1 := by
    rw [pow_succ,show 3^n*3*u=3*(3^n*u) by ring]; omega
  rw [last] at middle
  exact (odd_tower L n u hu).trans (middle.trans (odd_tower L (n+1) u hu).symm)

/-- **Purchase on the subclass `W ≡ 185 (mod 256)`**: only the helper comparison is
bought; every other equivalence is an ordinary walk. Same walk as
`cofactor_purchase`, with `companion184` in place of `crest_companion`. -/
theorem cofactor_purchase185 {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (phase : 3^(binaryOrder z-4)*oddUnit z%256=185)
    (gate : P (helper z) ↔ P (9*helper z-1)) :
    P (parent z) ↔ P (9*parent z-1) := by
  obtain ⟨height,up,_,shape⟩ := split_cofactor z
  let n := binaryOrder z-4
  have ex : binaryOrder z=n+4 := by dsimp [n]; omega
  have lower : 16*(2^n*oddUnit z)=cofactorX z := by
    conv_rhs => rw [←shape]
    rw [show 2^(binaryOrder z)=2^n*16 by rw [ex,pow_add]; rfl]
    ring
  change 16*(2^n*oddUnit z)=745472+53747712*z at lower
  have l : 2^n*oddUnit z-1=46591+3359232*z := by omega
  have r : 2^(n+1)*oddUnit z-1=93183+6718464*z := by
    rw [pow_succ,show 2^n*2*oddUnit z=2*(2^n*oddUnit z) by ring]; omega
  have b := cofactor_tower_bridge185 hp n (oddUnit z) up phase
  rw [l,r] at b
  exact (iterate_label hp 5 _ _ (parent_orbit z)).trans <|
    (iterate_label hp 12 _ _ (helper_orbit z)).symm.trans <| gate.trans <|
    (iterate_label hp 21 _ _ (helper_right_orbit z)).trans <|
    (iterate_label hp 5 _ _ (lower_mersenne_orbit z)).symm.trans <| b.trans <|
    (iterate_label hp 5 _ _ (upper_mersenne_orbit z)).trans
    (iterate_label hp 13 _ _ (parent_right_orbit z)).symm

/-- The actual-Below version: the helper is paid when `V (helper z) < V (parent z)`. -/
theorem cofactor_from_below185 {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (phase : 3^(binaryOrder z-4)*oddUnit z%256=185)
    (below : TriplingAgreementBelowWith V P (parent z))
    (price : V (helper z)<V (parent z)) :
    P (parent z) ↔ P (9*parent z-1) := by
  obtain ⟨pos,profile,_⟩ := helper_physical_and_smaller z
  exact cofactor_purchase185 hp z phase (below _ pos (by omega) price)

/-- The new subclass is disjoint from the landed one (`≡ 3 mod 4`). -/
theorem disjoint_from_landed (W : ℕ) (h : W % 256 = 185) : ¬ W % 4 = 3 := by omega

end CollatzConjecture.TriplingProfile214MersennePurchase185

#print axioms CollatzConjecture.TriplingProfile214MersennePurchase185.cofactor_purchase185
#print axioms CollatzConjecture.TriplingProfile214MersennePurchase185.cofactor_from_below185
