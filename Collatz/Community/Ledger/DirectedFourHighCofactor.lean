import Collatz.Community.Ledger.DirectedFourCofactorTransfer

/-! # Under the directed gap-four rule, a unit cofactor is equivalent to its high towers

`down_unit` gives P(2^h x − 1) → P(x). Here the converse is proved for every
h ≥ 15, by moving x to address 820 mod 2187 with a power of two and using
`gate820` and `all_high`. As a consequence, the upward comparison
P(B) → P(9B − 1) at a unit parent is equivalent to the single descent
P(2^15 B − 1) → P(4B − 1), from height fifteen to height two. So the upward
residual of `collatz_iff_directed_up_residual` is exactly a low-height
descent of the same type as `DirectedFourTowerGap.LowReverse`. -/
namespace CollatzConjecture.DirectedFourHighCofactor
open DirectedFourTowerGap (Forward all_high)
open DirectedFourCofactorTransfer (gate820 down_unit)

private theorem even_iter' (a k : ℕ) : shortcutStep^[k] (2^k*a)=a :=
  (CarryFreeShortcut.iterate_on_two_pow_mul a k).1

private theorem order_two :
    orderOf (ZMod.unitOfCoprime (n := 2187) 2 (by decide)) = 1458 := by
  let a := ZMod.unitOfCoprime (n := 2187) 2 (by decide)
  have card : Nat.card (ZMod 2187)ˣ = 1458 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have dvd : orderOf a ∣ 1458 := card ▸ orderOf_dvd_natCard a
  have le : orderOf a ≤ 1458 := Nat.le_of_dvd (by decide) dvd
  have cases : ∀ n : Fin 1459, n.val ∣ 1458 → n.val = 1458 ∨ n.val ∣ 729 ∨ n.val ∣ 486 := by
    decide +kernel
  rcases cases ⟨orderOf a, by omega⟩ dvd with eq | d729 | d486
  · exact eq
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d729
    have val := congrArg (fun v : (ZMod 2187)ˣ => v.val) eq
    change (2 : ZMod 2187)^729 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 2187)^729 ≠ 1) val)
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d486
    have val := congrArg (fun v : (ZMod 2187)ˣ => v.val) eq
    change (2 : ZMod 2187)^486 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 2187)^486 ≠ 1) val)

/-- Every ternary unit has a power-of-two multiple at address 820 mod 2187. -/
theorem mul_pow_two_820 {x : ℕ} (hx : x % 3 ≠ 0) : ∃ j : ℕ, (2^j*x)%2187 = 820 := by
  let a := ZMod.unitOfCoprime (n := 2187) 2 (by decide)
  have cop : x.Coprime 2187 := by
    rw [show 2187=3^7 by decide]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun d => hx (Nat.mod_eq_zero_of_dvd d)) |>.symm.pow_right 7
  let b := ZMod.unitOfCoprime (n := 2187) x cop
  let g := ZMod.unitOfCoprime (n := 2187) 820 (by decide)
  have card : Nat.card (ZMod 2187)ˣ = 1458 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have all : Subgroup.zpowers a = ⊤ := Subgroup.eq_top_of_card_eq (Subgroup.zpowers a)
    ((Nat.card_zpowers a).trans (order_two.trans card.symm))
  have mem : g*b⁻¹ ∈ Subgroup.zpowers a := by rw [all]; trivial
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp ((mem_powers_iff_mem_zpowers (x := a)).mpr mem)
  refine ⟨j, ?_⟩
  have assign : a^j*b = g := by rw [hj, inv_mul_cancel_right]
  have val := congrArg (fun v : (ZMod 2187)ˣ => v.val) assign
  have cast : ((2^j*x : ℕ) : ZMod 2187) = 820 := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, a, b, g,
      ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using val
  have v := congrArg ZMod.val cast
  rw [ZMod.val_natCast] at v
  exact v.trans (by decide)

/-- Under the directed gap-four rule, a ternary-unit cofactor rises to every
binary tower of height at least fifteen. -/
theorem up_high {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {x h : ℕ} (xp : 0 < x) (unit : x%3 ≠ 0) (hh : 15 ≤ h) : P x → P (2^h*x-1) := by
  intro px
  have unit' : (2^13*x)%3 ≠ 0 := by
    intro z
    have : 3 ∣ 2^13*x := Nat.dvd_of_mod_eq_zero z
    exact unit (Nat.mod_eq_zero_of_dvd
      ((Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 3 (2^13))).mp this))
  obtain ⟨j, hj⟩ := mul_pow_two_820 unit'
  let y := 2^(j+13)*x
  have yform : y = 2187*(y/2187)+820 := by
    have : y = 2^j*(2^13*x) := by dsimp [y]; ring
    rw [this] at *; omega
  have py : P y := by
    have e := OneFamilyChainEndToEnd.label_iterate inv (j+13) y
    rw [show shortcutStep^[j+13] y = x from even_iter' x (j+13)] at e
    exact e.mpr px
  have g := gate820 inv fwd (y/2187)
  rw [← yform] at g
  have p9 : P (9*y-1) := g.mp py
  have two : shortcutStep^[2] (4*y-1) = 9*y-1 := by
    have yp : 0 < y := by dsimp [y]; positivity
    obtain ⟨m, hm⟩ : ∃ m, y = m+1 := ⟨y-1, by omega⟩
    rw [hm]
    have o1 : shortcutStep (4*(m+1)-1) = 6*(m+1)-1 := by
      rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]; omega
    have o2 : shortcutStep (6*(m+1)-1) = 9*(m+1)-1 := by
      rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]; omega
    rw [Function.iterate_succ_apply, Function.iterate_one, o1, o2]
  have p4 : P (4*y-1) := by
    have e := OneFamilyChainEndToEnd.label_iterate inv 2 (4*y-1)
    rw [two] at e; exact e.mpr p9
  have tower : 4*y-1 = 2^(15+j)*x-1 := by
    congr 1; dsimp [y]; ring
  rw [tower] at p4
  have lo := all_high inv fwd (w := x) (h := 15) xp le_rfl j
  have hi := all_high inv fwd (w := x) (h := 15) xp le_rfl (h-15)
  rw [show 15+(h-15) = h by omega] at hi
  exact hi.mp (lo.mpr p4)

/-- Hence, under the directed rule, every unit cofactor is equivalent to each
of its high towers. -/
theorem unit_iff_high {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {x h : ℕ} (xp : 0 < x) (unit : x%3 ≠ 0) (hh : 15 ≤ h) : P x ↔ P (2^h*x-1) :=
  ⟨up_high inv fwd xp unit hh, down_unit inv fwd xp unit (by omega)⟩

/-- The upward residual comparison at a unit parent is exactly the descent of
its tower from height fifteen to height two. -/
theorem up_iff_descent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    {B : ℕ} (bp : 0 < B) (unit : B%3 ≠ 0) :
    (P B → P (9*B-1)) ↔ (P (2^15*B-1) → P (4*B-1)) := by
  have two : P (4*B-1) ↔ P (9*B-1) := by
    obtain ⟨m, hm⟩ : ∃ m, B = m+1 := ⟨B-1, by omega⟩
    have o1 : shortcutStep (4*(m+1)-1) = 6*(m+1)-1 := by
      rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]; omega
    have o2 : shortcutStep (6*(m+1)-1) = 9*(m+1)-1 := by
      rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]; omega
    have e := OneFamilyChainEndToEnd.label_iterate inv 2 (4*B-1)
    rw [hm, Function.iterate_succ_apply, Function.iterate_one, o1, o2] at e
    rw [hm]; exact e
  have hi := unit_iff_high inv fwd bp unit (le_refl 15)
  rw [hi, two]

#print axioms mul_pow_two_820
#print axioms up_high
#print axioms unit_iff_high
#print axioms up_iff_descent
end CollatzConjecture.DirectedFourHighCofactor
