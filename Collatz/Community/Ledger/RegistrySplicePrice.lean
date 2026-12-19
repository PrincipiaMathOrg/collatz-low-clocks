import Mathlib

/-! Exact rational slopes of Boolean words. A weakly surviving source
middle can be inserted after a strictly higher head. The endpoint bin
determines which physical tails can occur and which lifted tails suffice. -/
namespace CollatzConjecture.RegistrySplicePrice

def slope (w : List Bool) : ℚ := 3^(w.count true)/2^w.length

theorem slope_pos (w : List Bool) : 0 < slope w := by unfold slope;positivity

@[simp] theorem slope_nil : slope []=1 := by simp [slope]

@[simp] theorem slope_append (x y : List Bool) : slope (x++y)=slope x*slope y := by
  unfold slope
  rw [List.count_append,List.length_append,pow_add,pow_add]
  ring

def Weak (s : ℚ) (w : List Bool) := ∀ i ≤ w.length, 1 ≤ s*slope (w.take i)
def Strict (s : ℚ) (w : List Bool) := ∀ i, 0 < i → i ≤ w.length → 1 < s*slope (w.take i)

theorem weak_take {s : ℚ} {w : List Bool} (pass : Weak s w) (k : ℕ) :
    Weak s (w.take k) := by
  intro i le
  have b := List.length_take_le k w
  have c := List.length_take_le' k w
  rw [List.take_take,Nat.min_eq_left (by omega)]
  exact pass i (by omega)

theorem weak_tail {s hi : ℚ} {m t : List Bool} (pass : Weak s (m++t))
    (upper : s*slope m ≤ hi) : Weak hi t := by
  intro i le
  have test := pass (m.length+i) (by simp;omega)
  rw [List.take_append, List.take_of_length_le (by omega : m.length ≤ m.length+i)] at test
  simp only [Nat.add_sub_cancel_left,slope_append] at test
  have p := mul_le_mul_of_nonneg_right upper (slope_pos (t.take i)).le
  linarith only [test,p,show s*(slope m*slope (t.take i))=(s*slope m)*slope (t.take i) by ring]

theorem strict_join {s : ℚ} {x y : List Bool} (head : Strict s x)
    (tail : Strict (s*slope x) y) : Strict s (x++y) := by
  intro i pos le
  by_cases first : i ≤ x.length
  · rw [List.take_append_of_le_length first]
    exact head i pos first
  · have idx : 0 < i-x.length := by omega
    have bound : i-x.length ≤ y.length := by simp only [List.length_append] at le;omega
    have ht := tail (i-x.length) idx bound
    rw [List.take_append,List.take_of_length_le (by omega : x.length ≤ i),slope_append]
    simpa only [mul_assoc] using ht

/-- X=s·slope(m) is measured at the actual retained middle. -/
theorem splice {s lo : ℚ} {h m t : List Bool}
    (weak : Weak s m) (head : Strict 1 h) (margin : s < slope h) (pos : 0 < s)
    (bin : lo ≤ s*slope m)
    (tail : Strict (lo*(slope h/s)) t) (last : 32 ≤ lo*(slope h/s)*slope t) :
    Strict 1 (h++m++t) ∧ 32 ≤ slope (h++m++t) := by
  have mid : Strict (1*slope h) m := by
    intro i _ le
    have hi := mul_lt_mul_of_pos_right margin (slope_pos (m.take i))
    simpa only [one_mul] using (weak i le).trans_lt hi
  have actual : lo*(slope h/s) ≤ slope (h++m) := by
    rw [slope_append]
    have scale := mul_le_mul_of_nonneg_right bin (div_nonneg (slope_pos h).le pos.le)
    convert scale using 1 <;> field_simp <;> ring
  have finish : Strict (1*slope (h++m)) t := by
    intro i j b
    simpa only [one_mul] using (tail i j b).trans_le
      (mul_le_mul_of_nonneg_right actual (slope_pos _).le)
  exact ⟨strict_join (strict_join head mid) finish,
    by rw [slope_append];exact last.trans (mul_le_mul_of_nonneg_right actual (slope_pos t).le)⟩

end CollatzConjecture.RegistrySplicePrice
