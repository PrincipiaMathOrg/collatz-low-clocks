import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.MonksWords

namespace CollatzConjecture.Row314HeavyWords
open Function Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

def length (n : ℕ) := 35*n
def period (n : ℕ) := 2^length n
def bound : ℕ := 2^4096*196609
def buyer (q : ℕ) := 82+576*q
def lower (q : ℕ) := 107+729*q
def upper (q : ℕ) := 935+6561*q

def heavy (n : ℕ) : Finset ℕ :=
  (range (period n)).filter fun x => 21*n < shortcutOddCount (length n) x

theorem count (n : ℕ) : (heavy n).card ≤ 2^(34*n) := by
  let a : ℝ := 3/2
  have ha : 1≤a := by norm_num [a]
  have small : (1+a)^35 ≤ (2:ℝ)^34*a^21 := by norm_num [a]
  have total : (∑ x ∈ range (period n), a ^ shortcutOddCount (length n) x)=(1+a)^length n := by
    simpa [period] using sum_shortcutOddCount_pow_dyadic a (length n) 1
  have est : (1+a)^length n ≤ (2:ℝ)^(34*n)*a^(21*n) := by
    unfold length
    rw [pow_mul,pow_mul,pow_mul,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) small _
  have cmp : ((heavy n).card:ℝ) ≤ (2:ℝ)^(34*n) := by
    apply le_of_mul_le_mul_right _ (show 0<a^(21*n) by positivity)
    calc
      _ = ∑ _x ∈ heavy n, a^(21*n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ heavy n, a^shortcutOddCount (length n) x := by
        exact sum_le_sum fun _ h => pow_le_pow_right₀ ha (mem_filter.mp h).2.le
      _ ≤ ∑ x ∈ range (period n), a^shortcutOddCount (length n) x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
      _ ≤ _ := total.le.trans est
  exact_mod_cast cmp

def rare (n a s : ℕ) : Finset ℕ :=
  (range (period n)).filter fun q => 21*n < shortcutOddCount (length n) (a+s*q)

theorem rare_count (n a s : ℕ) (odd : Odd s) : (rare n a s).card ≤ 2^(34*n) := by
  let f := fun q => (a+s*q)%period n
  apply le_trans _ (count n)
  apply card_le_card_of_injOn f
  · intro q hq
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    dsimp [f,period];rw [shortcutOddCount_mod_pow]
    exact (mem_filter.mp hq).2
  · intro x hx y hy same
    have cop : Nat.Coprime (period n) s := (Nat.coprime_two_left.mpr odd).pow_left _
    have eq : a+s*x ≡ a+s*y [MOD period n] := same
    have reduced : x%period n=y%period n := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel' a eq)
    simpa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using reduced

def exceptSet (n : ℕ) := rare n 107 729 ∪ rare n 935 6561

theorem both_count (n : ℕ) : (exceptSet n).card ≤ 2^(34*n+1) := by
  unfold exceptSet
  apply (card_union_le ..).trans
  have lo := rare_count n 107 729 (by decide)
  have hi := rare_count n 935 6561 (by decide)
  rw [pow_succ];omega

theorem shifts (q : ℕ) :
    shortcutStep^[6] (buyer q)=lower q ∧ shortcutStep^[6] (9*buyer q-1)=upper q := by
  have a : buyer q=82+2^6*(9*q) := by unfold buyer;ring
  have b : 9*buyer q-1=737+2^6*(81*q) := by unfold buyer;omega
  rw [b,a,shortcutIterate_add_pow,shortcutIterate_add_pow]
  rw [show shortcutStep^[6] 82=107 by decide,show shortcutStep^[6] 737=935 by decide,
    show shortcutSlope 6 82=81 by decide,show shortcutSlope 6 737=81 by decide]
  unfold lower upper
  constructor <;> ring

theorem light {q n a s : ℕ} (good : q%period n ∉ rare n a s) :
    shortcutOddCount (length n) (a+s*q) ≤ 21*n := by
  have bad : shortcutOddCount (length n) (a+s*(q%period n)) ≤ 21*n := by
    by_contra! bigger
    exact good (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),bigger⟩)
  have eq : (a+s*(q%period n))%period n=(a+s*q)%period n := by simp [Nat.add_mod,Nat.mul_mod]
  unfold period at eq
  rw [←shortcutOddCount_mod_pow (length n) (a+s*q),←eq,shortcutOddCount_mod_pow]
  exact bad

private theorem margin {n : ℕ} (big : 2746 ≤ n) : bound * 13 < 3^n := by
  have e : bound*13 < 3^2746 := by unfold bound;decide +kernel
  exact e.trans_le (Nat.pow_le_pow_right (by decide) big)

theorem compress {n x b : ℕ} (big : 2746 ≤ n) (room : period n ≤ b)
    (size : x ≤ 12*b) (good : shortcutOddCount (length n) x ≤ 21*n) :
    bound * shortcutStep^[length n] x < b := by
  have bp : 0<b := lt_of_lt_of_le (Nat.two_pow_pos _) room
  have p : 3^n*3^(21*n) ≤ 2^length n := by
    rw [←pow_add,show n+21*n=22*n by omega,length,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^22 ≤ (2:ℕ)^35) n
  have small : 3^length n ≤ 3^(21*n)*2^length n := by
    rw [show (3:ℕ)^length n = 3^(21*n)*3^(14*n) by rw [←pow_add];unfold length;congr 1;omega]
    apply Nat.mul_le_mul_left
    rw [length,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^14 ≤ (2:ℕ)^35) n
  have slope : shortcutSlope (length n) x ≤ 3^(21*n) := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_le_pow_right (by decide) good
  have short : 2^length n * shortcutStep^[length n] x ≤ 3^(21*n)*(13*b) := by
    calc
      _ ≤ 2^length n * (shortcutStep^[length n] x + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := (shortcutIterate_add_one_bounds _ _).2
      _ ≤ 3^(21*n)*(12*b) + 3^(21*n)*b :=
        Nat.add_le_add (Nat.mul_le_mul slope size) (small.trans (Nat.mul_le_mul_left _ room))
      _ = _ := by ring
  have cost : bound*3^(21*n)*13 < 2^length n := by
    rw [Nat.mul_right_comm]
    exact (Nat.mul_lt_mul_of_pos_right (margin big) (by positivity)).trans_le p
  apply Nat.lt_of_mul_lt_mul_left (a:=2^length n)
  calc
    _ = bound*(2^length n * shortcutStep^[length n] x) := by ac_rfl
    _ ≤ bound*(3^(21*n)*(13*b)) := Nat.mul_le_mul_left _ short
    _ = bound*3^(21*n)*13*b := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right cost bp

def clock (n : ℕ) := length n + 6

theorem enter {n q : ℕ} (big : 2746 ≤ n) (room : period n ≤ buyer q)
    (good : q%period n ∉ exceptSet n) :
    let b := buyer q
    let x := shortcutStep^[clock n] b
    let y := shortcutStep^[clock n] (9*b-1)
    0 < x ∧ 0 < y ∧ bound*max x y < b := by
  have lo := light (n:=n) (q:=q) (a:=107) (s:=729) (fun u => good (mem_union.mpr (.inl u)))
  have hi := light (n:=n) (q:=q) (a:=935) (s:=6561) (fun u => good (mem_union.mpr (.inr u)))
  dsimp only [clock]
  rw [iterate_add_apply,iterate_add_apply,(shifts q).1,(shifts q).2]
  refine ⟨Monks.shortcut_iterate_pos (by unfold lower;omega) _,
    Monks.shortcut_iterate_pos (by unfold upper;omega) _,?_⟩
  rcases le_total (shortcutStep^[length n] (lower q)) (shortcutStep^[length n] (upper q)) with h|h
  · rw [max_eq_right h];exact compress big room (by unfold upper buyer;omega) hi
  · rw [max_eq_left h];exact compress big room (by unfold lower buyer;omega) lo

#print axioms count
#print axioms rare_count
#print axioms both_count
#print axioms enter
end CollatzConjecture.Row314HeavyWords
