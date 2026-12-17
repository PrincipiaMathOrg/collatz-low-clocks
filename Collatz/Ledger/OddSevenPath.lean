import Collatz.Ledger.OddSevenStep
import Collatz.Ledger.OddDivisionOptimality

/-! # Uniform comparison at equal odd depths, permitting arbitrary crossings -/

namespace CollatzConjecture.OddSeven

open Function Erdos1135.Tao

set_option maxHeartbeats 4000000

def update (t : ℚ) (e : ℕ) := (1+2^e*t)/3

/-- Read the exponents backwards from the common endpoint.
The test used in the theorems starts with terminal correction one. -/
def Room : ℚ → List ℕ → Prop
  | t, [] => t < 7
  | t, e::es => t < 7 ∧ Room (update t e) es

theorem Room.left {t : ℚ} {w : List ℕ} (h : Room t w) : t < 7 := by
  cases w with
  | nil => exact h
  | cons => exact h.1

theorem Room.mono {t s : ℚ} {w : List ℕ} (h : Room t w) (hs : s ≤ t) :
    Room s w := by
  induction w generalizing t s with
  | nil => exact hs.trans_lt h.left
  | cons e es ih =>
    refine ⟨hs.trans_lt h.left,ih h.2 ?_⟩
    unfold update
    gcongr

theorem Room.raise {t : ℚ} {w : List ℕ} (h : Room t w) :
    ∃ s : ℚ, t < s ∧ Room s w := by
  induction w generalizing t with
  | nil => exact exists_between h.left
  | cons e es ih =>
    obtain ⟨v,hv,hr⟩ := ih h.2
    have z : 0 < (2:ℚ)^e := by positivity
    have hz : t < (3*v-1)/2^e := by
      rw [lt_div_iff₀ z]
      unfold update at hv
      linarith
    let s := min ((7+t)/2) ((3*v-1)/2^e)
    refine ⟨s,lt_min (by linarith [h.left]) hz,?_⟩
    have top : s ≤ (7+t)/2 := min_le_left _ _
    have b : s*2^e ≤ 3*v-1 :=
      (le_div_iff₀ z).mp (min_le_right _ _)
    refine ⟨by linarith [h.left],hr.mono ?_⟩
    unfold update
    linarith

theorem Room.end_lt {t : ℚ} {w : List ℕ} (h : Room t w) :
    w.foldl update t < 7 := by
  induction w generalizing t with
  | nil => exact h
  | cons e es ih => exact ih h.2

theorem traverse {m : ℤ} {t : ℚ} {u v y x : ℕ} {w b : List ℕ}
    (s : Strip m (gap m u v) t) (lo : 1 < t) (win : Room t w)
    (len : w.length = b.length)
    (hw : OddInverseDivisionPath u w y) (hb : OddInverseDivisionPath v b x) :
    Strip (m+w.sum-b.sum) (gap (m+w.sum-b.sum) y x) (w.foldl update t) := by
  induction w generalizing m t u v b with
  | nil =>
    have z : b=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst b
    obtain ⟨rfl,_⟩ := hw
    obtain ⟨rfl,_⟩ := hb
    simpa using s
  | cons e es ih =>
    cases b with
    | nil => simp at len
    | cons p ps =>
      obtain ⟨he,_,Y,hY,hy,rest⟩ := hw
      obtain ⟨hp,hv,X,hX,hx,more⟩ := hb
      have ht : 3*update t e = 1 + 2^e*t := by unfold update; ring
      have next := step s lo win.left ht win.2.left he hp hv hY hX hy hx
      have low : 1 < update t e := by
        have a : (2:ℚ)^1 ≤ 2^e := pow_le_pow_right₀ (by norm_num) he
        have v := mul_lt_mul_of_pos_left lo (by positivity : 0 < (2:ℚ)^e)
        linarith
      have r := ih next low win.2 (by simpa using len) rest more
      simp only [List.sum_cons,List.foldl_cons, Nat.cast_add]
      rw [show m+(e+es.sum:ℤ)-(p+ps.sum:ℤ) = m+e-p+es.sum-ps.sum by omega]
      exact r

theorem bound {m : ℤ} {y x : ℕ} {t : ℚ}
    (h : Strip m (gap m y x) t) (hi : t < 7) :
    m ≤ 4 ∧ y ≤ 16*x+17 ∧ (m=4 → y=16*x+17 ∧ 390 < 64*t) := by
  have z := h.cap
  have a : (2:ℚ)^m ≤ 2^(4:ℤ) := zpow_le_zpow_right₀ (by norm_num) z
  have b : (2:ℚ)^m * x ≤ 16*x := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num at a
    exact a
  have c : gap m y x ≤ 17 := by
    rcases h.2 with ⟨_,u⟩ | ⟨d,l,hr,hd,_⟩
    · linarith
    · rw [hd]
      exact_mod_cast (row_bounds hr).2.2.2.1
  unfold gap at c
  have d : (y:ℚ) ≤ 16*x+17 := by linarith
  refine ⟨z,by exact_mod_cast d,?_⟩
  intro eq
  rcases h.2 with ⟨hn,_⟩ | ⟨q,l,hr,hq,hl⟩
  · omega
  obtain ⟨rfl,rfl⟩ := (row_bounds hr).2.2.2.2 eq
  rw [eq] at hq
  norm_num [gap] at hq
  have hx : (y:ℚ)=16*x+17 := by linarith
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hl⟩

theorem compare {z y x : ℕ} {w b : List ℕ} (win : Room 1 w)
    (len : w.length = b.length)
    (hw : OddInverseDivisionPath z w y) (hb : OddInverseDivisionPath z b x) :
    w.sum ≤ b.sum+4 ∧ y ≤ 16*x+17 := by
  obtain ⟨t,lo,ht⟩ := win.raise
  have r := traverse (Strip.init lo) lo ht len hw hb
  obtain ⟨h,h',_⟩ := bound r ht.end_lt
  exact ⟨by omega,h'⟩

theorem compare_unit {z y x f Y : ℕ} {w b : List ℕ}
    (win : Room 1 (w++[f])) (hf : 0 < f) (hY : 3*Y+1=2^f*y)
    (unit : x%3 ≠ 0) (len : w.length = b.length)
    (hw : OddInverseDivisionPath z w y) (hb : OddInverseDivisionPath z b x) :
    w.sum ≤ b.sum+3 := by
  obtain ⟨t,lo,ht⟩ := win.raise
  have split : ∀ (l : List ℕ) (a : ℚ), Room a (l++[f]) → Room a l := by
    intro l
    induction l with
    | nil => exact fun _ h => h.left
    | cons e es ih => exact fun _ h => ⟨h.left,ih _ h.2⟩
  have hw' := split w t ht
  have r := traverse (Strip.init lo) lo hw' len hw hb
  obtain ⟨cap,_,edge⟩ := bound r hw'.end_lt
  by_contra! hn
  obtain ⟨eq,large⟩ := edge (by omega)
  have hlim := ht.end_lt
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at hlim
  have hf1 : f=1 := by
    by_contra! hg
    have t2 : (2:ℚ)^2 ≤ 2^f := pow_le_pow_right₀ (by norm_num) (by omega)
    have pos : 0 < w.foldl update t := by linarith
    have a := mul_le_mul_of_nonneg_right t2 pos.le
    change (1+(2:ℚ)^f*w.foldl update t)/3 < 7 at hlim
    linarith
  rw [hf1,eq] at hY
  norm_num at hY
  omega

theorem length {x : ℕ} (hx : Odd x) (n : ℕ) :
    (syracuseInverseDivisionWord n x hx).length = n := by
  simp only [syracuseInverseDivisionWord, List.length_reverse, List.length_map]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (syracuseValuationPNatList n (syracuse x) (syracuse_odd x)).length + 1 = n + 1
    exact congrArg (·+1) (ih (syracuse_odd x))

theorem sum {x : ℕ} (hx : Odd x) (n : ℕ) :
    (syracuseInverseDivisionWord n x hx).sum =
    taoTupleWeight (syracuseValuationPNatList n x hx) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let e : ℕ+ := ⟨syracuseExponent x, syracuseExponent_pos_of_odd hx⟩
    have u : syracuseInverseDivisionWord (n+1) x hx =
        syracuseInverseDivisionWord n (syracuse x) (syracuse_odd x) ++ [syracuseExponent x] := by
      change ((e :: syracuseValuationPNatList n (syracuse x) (syracuse_odd x)).map
        (fun a : ℕ+ => (a : ℕ))).reverse = _
      rw [List.map_cons,List.reverse_cons]
      rfl
    rw [u,List.sum_append,List.sum_singleton,ih]
    change taoTupleWeight (syracuseValuationPNatList n (syracuse x) (syracuse_odd x)) +
      syracuseExponent x = syracuseExponent x +
      taoTupleWeight (syracuseValuationPNatList n (syracuse x) (syracuse_odd x))
    exact Nat.add_comm _ _

/-- At any common odd depth a legal competing start can save at most four
divisions, provided the reference has correction below seven throughout. -/
theorem syracuse_compare {y x n : ℕ} (hy : Odd y) (hx : Odd x)
    (room : Room 1 (syracuseInverseDivisionWord n y hy))
    (meet : syracuse^[n] y = syracuse^[n] x) :
    taoTupleWeight (syracuseValuationPNatList n y hy) ≤
      taoTupleWeight (syracuseValuationPNatList n x hx) + 4 ∧ y ≤ 16*x+17 := by
  have a := syracuseInverseDivisionWord_legal hy n
  have b := syracuseInverseDivisionWord_legal hx n
  rw [← meet] at b
  have z := compare room ((length hy n).trans (length hx n).symm) a b
  rw [sum hy n,sum hx n] at z
  exact z

/-- The saving is at most three on a ternary unit if one preceding
reference step also respects the bound. -/
theorem syracuse_unit {y x n Y f : ℕ} (hy : Odd y) (hx : Odd x)
    (room : Room 1 (syracuseInverseDivisionWord n y hy ++ [f]))
    (hf : 0 < f) (prev : 3*Y+1=2^f*y) (unit : x%3 ≠ 0)
    (meet : syracuse^[n] y = syracuse^[n] x) :
    taoTupleWeight (syracuseValuationPNatList n y hy) ≤
      taoTupleWeight (syracuseValuationPNatList n x hx) + 3 := by
  have a := syracuseInverseDivisionWord_legal hy n
  have b := syracuseInverseDivisionWord_legal hx n
  rw [← meet] at b
  have z := compare_unit room hf prev unit ((length hy n).trans (length hx n).symm) a b
  rw [sum hy n,sum hx n] at z
  exact z

#print axioms Room.raise
#print axioms traverse
#print axioms compare
#print axioms compare_unit
#print axioms syracuse_compare
#print axioms syracuse_unit

end CollatzConjecture.OddSeven
