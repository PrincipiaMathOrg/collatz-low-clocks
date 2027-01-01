import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.Row314SeedMergerDichotomy

open Function

def lower (h : ℕ) : ℕ := 82+288*h

def upper (h : ℕ) : ℕ := 9*lower h-1

def InCycle (x : ℕ) : Prop := x=1 ∨ x=2

def Direct (h j : ℕ) : Prop := (shortcutStep^[j]) (lower h)=(shortcutStep^[j]) (upper h)

def Balanced (h j : ℕ) : Prop := Direct h j ∧ shortcutSlope j (lower h)=9*shortcutSlope j (upper h)

private theorem upper_form (a : ℕ) : upper a=737+2592*a := by
  unfold upper lower
  have eq : 9*(82+288*a)=1+(737+2592*a) := by ring
  omega

private theorem cycle_step {x : ℕ} (cyc : InCycle x) : InCycle (shortcutStep x) := by
  rcases cyc with one | two
  · rw [one]; exact Or.inr (by decide)
  · rw [two]; exact Or.inl (by decide)

private theorem cycle_steps {x : ℕ} (cyc : InCycle x) (d : ℕ) : InCycle ((shortcutStep^[d]) x) := by
  induction d with
  | zero => exact cyc
  | succ d ih => rw [iterate_succ_apply']; exact cycle_step ih

private theorem cycle_injective {x y : ℕ} (cx : InCycle x) (cy : InCycle y)
    (same : shortcutStep x=shortcutStep y) : x=y := by
  rcases cx with hx | hx <;> rcases cy with hy | hy <;> rw [hx,hy] at same ⊢ <;> try rfl
  · exact False.elim ((by decide : shortcutStep 1≠shortcutStep 2) same)
  · exact False.elim ((by decide : shortcutStep 2≠shortcutStep 1) same)

private theorem cycle_iterate_injective {x y : ℕ} (cx : InCycle x) (cy : InCycle y) (d : ℕ)
    (same : (shortcutStep^[d]) x=(shortcutStep^[d]) y) : x=y := by
  induction d with
  | zero => exact same
  | succ d ih =>
    rw [iterate_succ_apply',iterate_succ_apply'] at same
    exact ih (cycle_injective (cycle_steps cx d) (cycle_steps cy d) same)

private theorem translated {a n j : ℕ} (w : ℕ) (fit : j≤n+5) :
    (shortcutStep^[j]) (lower (a+2^n*w)) =
        (shortcutStep^[j]) (lower a)+shortcutSlope j (lower a)*(9*2^(n+5-j)*w) ∧
    (shortcutStep^[j]) (upper (a+2^n*w)) =
        (shortcutStep^[j]) (upper a)+shortcutSlope j (upper a)*(81*2^(n+5-j)*w) := by
  have pow : (2:ℕ)^j*2^(n+5-j)=2^n*2^5 := by
    rw [← pow_add,Nat.add_sub_of_le fit,pow_add]
  constructor
  · have eq : lower (a+2^n*w)=lower a+2^j*(9*2^(n+5-j)*w) := by
      unfold lower
      calc
        _ = 82+288*a+9*(2^n*2^5)*w := by ring
        _ = _ := by rw [← pow]; ring
    rw [eq,shortcutIterate_add_pow]
  · have eq : upper (a+2^n*w)=upper a+2^j*(81*2^(n+5-j)*w) := by
      rw [upper_form,upper_form]
      calc
        _ = 737+2592*a+81*(2^n*2^5)*w := by ring
        _ = _ := by rw [← pow]; ring
    rw [eq,shortcutIterate_add_pow]

theorem direct_later {h i j : ℕ} (order : i≤j) (atI : Direct h i) : Direct h j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
  unfold Direct at *
  rw [Nat.add_comm i d,iterate_add_apply,iterate_add_apply,atI]

/-- The two eventual cycle phases and the multiplier ratio completely
determine whether the anchor pair is balanced at every later clock. -/
theorem balanced_later_iff {a j : ℕ}
    (lo : InCycle ((shortcutStep^[j]) (lower a)))
    (hi : InCycle ((shortcutStep^[j]) (upper a))) (d : ℕ) :
    Balanced a (j+d) ↔ Balanced a j := by
  unfold Balanced Direct
  constructor
  · rintro ⟨meet,gain⟩
    rw [Nat.add_comm j d,iterate_add_apply,iterate_add_apply] at meet
    have centre := cycle_iterate_injective lo hi d meet
    rw [shortcutSlope_add,shortcutSlope_add,centre] at gain
    have pos : 0<shortcutSlope d ((shortcutStep^[j]) (upper a)) := by
      rw [shortcutSlope_eq_three_pow]; positivity
    exact ⟨centre,Nat.eq_of_mul_eq_mul_right pos (by rw [Nat.mul_assoc]; exact gain)⟩
  · rintro ⟨centre,gain⟩
    constructor
    · rw [Nat.add_comm j d,iterate_add_apply,iterate_add_apply,centre]
    · rw [shortcutSlope_add,shortcutSlope_add,centre,gain,Nat.mul_assoc]

/-- A balanced anchor gives a uniform free merger at its own clock. The
required binary exponent on the index is only the clock minus five. -/
theorem direct_of_balanced {a j n : ℕ} (fit : j≤n+5) (good : Balanced a j) (w : ℕ) :
    Direct (a+2^n*w) j := by
  obtain ⟨l,r⟩ := translated w fit
  rcases good with ⟨centre,gain⟩
  unfold Direct at *
  rw [l,r,centre,gain]
  ring

private theorem no_direct_later {a j n d w : ℕ} (fit : j+d≤n+5) (positive : 0<w)
    (lo : InCycle ((shortcutStep^[j]) (lower a)))
    (hi : InCycle ((shortcutStep^[j]) (upper a))) (bad : ¬Balanced a j) :
    ¬Direct (a+2^n*w) (j+d) := by
  intro direct
  unfold Direct at direct
  obtain ⟨l,r⟩ := translated w fit
  rw [l,r] at direct
  have modulo := congrArg (fun x : ℕ => x%9) direct
  have divL : 9 ∣ shortcutSlope (j+d) (lower a)*(9*2^(n+5-(j+d))*w) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 9 _) _) _
  have divR : 9 ∣ shortcutSlope (j+d) (upper a)*(81*2^(n+5-(j+d))*w) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9∣81) _) _) _
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd divL,Nat.add_zero,Nat.mod_mod,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd divR,Nat.add_zero,Nat.mod_mod] at modulo
  have ll : InCycle ((shortcutStep^[j+d]) (lower a)) := by
    rw [Nat.add_comm j d,iterate_add_apply]
    exact cycle_steps lo d
  have rr : InCycle ((shortcutStep^[j+d]) (upper a)) := by
    rw [Nat.add_comm j d,iterate_add_apply]
    exact cycle_steps hi d
  have eq : Direct a (j+d) := by
    unfold Direct
    rcases ll with hl | hl <;> rcases rr with hr | hr <;> rw [hl,hr] at modulo ⊢ <;> omega
  rw [show (shortcutStep^[j+d]) (lower a)=(shortcutStep^[j+d]) (upper a) from eq] at direct
  have coeff : shortcutSlope (j+d) (lower a)*(9*2^(n+5-(j+d))*w)=
      shortcutSlope (j+d) (upper a)*(81*2^(n+5-(j+d))*w) := Nat.add_left_cancel direct
  have m : 0<9*2^(n+5-(j+d))*w := by positivity
  have gain : shortcutSlope (j+d) (lower a)=9*shortcutSlope (j+d) (upper a) := by
    apply Nat.eq_of_mul_eq_mul_right m
    calc
      _ = shortcutSlope (j+d) (upper a)*(81*2^(n+5-(j+d))*w) := coeff
      _ = _ := by ring
  exact bad ((balanced_later_iff lo hi d).mp ⟨eq,gain⟩)

/-- An unbalanced second-cycle anchor forbids every positive displacement
from merging through the entire available binary precision. -/
theorem no_direct_through_width {a j n : ℕ} (readyWidth : j≤n+5)
    (lo : InCycle ((shortcutStep^[j]) (lower a)))
    (hi : InCycle ((shortcutStep^[j]) (upper a))) (bad : ¬Balanced a j)
    {w k : ℕ} (positive : 0<w) (fit : k≤n+5) : ¬Direct (a+2^n*w) k := by
  intro meet
  let H := max k j
  have Hfit : H≤n+5 := max_le fit readyWidth
  have after : j≤H := le_max_right _ _
  have later := direct_later (show k≤H from le_max_left _ _) meet
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le after
  rw [hd] at Hfit later
  exact no_direct_later Hfit positive lo hi bad later

/-- Every bounded direct-merger search misses an entire more precise
punctured subcylinder of any unbalanced seed. -/
theorem cofinal_no_direct {a j : ℕ}
    (lo : InCycle ((shortcutStep^[j]) (lower a)))
    (hi : InCycle ((shortcutStep^[j]) (upper a))) (bad : ¬Balanced a j)
    (bound w : ℕ) : ∀ k≤bound, ¬Direct (a+2^(j+5480+bound)*(w+1)) k := by
  intro k hk
  exact no_direct_through_width (by omega) lo hi bad (by omega) (by omega)

/-- Across the entire seed cylinder, a uniform shortcut clock exists exactly
when its positive cycle phases and affine multipliers agree at the Ready clock. -/
theorem uniform_clock_iff {a j : ℕ}
    (lo : InCycle ((shortcutStep^[j]) (lower a)))
    (hi : InCycle ((shortcutStep^[j]) (upper a))) :
    (∃ k, ∀ w, 0<w → Direct (a+2^(j+5480)*w) k) ↔ Balanced a j := by
  constructor
  · rintro ⟨k,hit⟩
    by_contra bad
    have conflict := cofinal_no_direct lo hi bad k 0 k le_rfl
    have withShift := hit (2^k) (by positivity)
    rw [show a+2^(j+5480+k)*(0+1)=a+2^(j+5480)*2^k by rw [pow_add,zero_add,Nat.mul_one]] at conflict
    exact conflict withShift
  · intro good
    exact ⟨j,fun w _ => direct_of_balanced (by omega) good w⟩

#print axioms balanced_later_iff
#print axioms direct_of_balanced
#print axioms no_direct_through_width
#print axioms cofinal_no_direct
#print axioms uniform_clock_iff
end CollatzConjecture.Row314SeedMergerDichotomy
