import Collatz.Community.Ledger.RegistryRowZeroWordCount
import Collatz.Community.Ledger.RowZeroBallotConvolution
import Collatz.Community.Ledger.RowZeroLiveResidual4

/-! The two ballot words record the same trajectory, cut at a least-clock
paid route to the upper arm. Together they recover the cheap ancestor. -/
namespace CollatzConjecture.RowZeroShortRoutes
open Function Finset RegistryRowZeroWordCount RowZeroBallotConvolution
open FullHorizonOccupancy RegistryPhysicalWords ParityCylinder

private theorem power_slack (c k : ℕ) (hk : k ≤ c) :
    (c+1)^k*(c-k) ≤ c^k*c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have kk : k ≤ c := by omega
    have split : c-k = (c-(k+1))+1 := by omega
    have step : (c+1)*(c-(k+1)) ≤ c*(c-k) := by
      rw [split, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    calc
      _ = (c+1)^k*((c+1)*(c-(k+1))) := by rw [pow_succ]; ring
      _ ≤ (c+1)^k*(c*(c-k)) := Nat.mul_le_mul_left _ step
      _ = c*((c+1)^k*(c-k)) := by ring
      _ ≤ c*(c^k*c) := Nat.mul_le_mul_left _ (ih kk)
      _ = _ := by rw [pow_succ]; ring

/-- At the row-zero shell scale, a prefix staying above the stated floor
loses at most the factor 2000/1999 in the pure parity slope estimate. -/
theorem prefix_growth (L i x : ℕ) (hi : i ≤ L+1)
    (inputs : ∀ j < i, 2000*(L+1) ≤ shortcutStep^[j] x) :
    1999*2^i*shortcutStep^[i] x ≤ 2000*3^(shortcutOddCount i x)*x := by
  let c := 2000*(L+1)
  let k := shortcutOddCount i x
  have kk : k ≤ i := shortcutOddCount_le i x
  have room : 1999*(3*(L+1)) ≤ 3*c-k := by dsimp [c]; omega
  have slack := power_slack (3*c) k (by dsimp [c]; omega)
  have scaled := scaled_orbit_prefix c i x inputs
  have cmp :
      (1999*2^i*shortcutStep^[i] x)*(3*(L+1)*c^k) ≤
      (2000*3^k*x)*(3*(L+1)*c^k) := calc
    _ = (1999*(3*(L+1)))*(2^i*c^k*shortcutStep^[i] x) := by ring
    _ ≤ (3*c-k)*(2^i*c^k*shortcutStep^[i] x) := Nat.mul_le_mul_right _ room
    _ ≤ (3*c-k)*((3*c+1)^k*x) := Nat.mul_le_mul_left _ scaled
    _ = ((3*c+1)^k*(3*c-k))*x := by ring
    _ ≤ ((3*c)^k*(3*c))*x := Nat.mul_le_mul_right _ slack
    _ = _ := by rw [mul_pow]; dsimp [c]; ring
  exact Nat.le_of_mul_le_mul_right cmp (by dsimp [c]; positivity)

private theorem band_floor (L : ℕ) (hl : 40 ≤ L) :
    8589934592*(L+1) ≤ 2^L := by
  induction L, hl using Nat.le_induction with
  | base => decide
  | succ L hl ih => rw [pow_succ]; omega

private theorem pos_iterate {x : ℕ} (xp : 0 < x) (i : ℕ) :
    0 < shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => exact xp
  | succ i ih =>
    rw [iterate_succ_apply]
    apply ih
    unfold shortcutStep
    split
    · rename_i e
      rw [Nat.even_iff] at e
      omega
    · omega

private theorem bits_append (a b x : ℕ) :
    bits (a+b) x = bits a x ++ bits b (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => simp [bits]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega, iterate_succ_apply]
    simp only [bits, ih, List.cons_append]

private def shell (i x : ℕ) : ℕ := 2^i + x % 2^i

private theorem shell_mem (i x : ℕ) : shell i x ∈ Ico (2^i) (2^(i+1)) := by
  have b := Nat.mod_lt x (show 0 < 2^i by positivity)
  rw [mem_Ico,pow_succ]
  unfold shell
  omega

private theorem word_shell (i x : ℕ) : bits i (shell i x) = bits i x := by
  apply bits_of_code
  rw [← parityCode_mod_pow i (shell i x), ← parityCode_mod_pow i x]
  have e : shell i x % 2^i = x % 2^i := by simp [shell]
  rw [e]

private theorem shell_prefix {j i x : ℕ} (h : i ≤ j) :
    shortcutOddCount i (shell j x) = shortcutOddCount i x := by
  rw [← prefix_count (n:=shell j x) h, ← prefix_count (n:=x) h, word_shell]

private theorem same_ancestor {m j x y : ℕ} (hj : j ≤ m) (hx : x < 2^m) (hy : y < 2^m)
    (lo : shell j x = shell j y)
    (hi : shell (m-j) (shortcutStep^[j] x) = shell (m-j) (shortcutStep^[j] y)) : x=y := by
  have initialWord : bits j x = bits j y := by rw [← word_shell j x, lo, word_shell]
  have suffix : bits (m-j) (shortcutStep^[j] x) = bits (m-j) (shortcutStep^[j] y) := by
    rw [← word_shell (m-j) (shortcutStep^[j] x), hi, word_shell]
  have code : bits m x=bits m y := by
    rw [← show j+(m-j)=m by omega, bits_append, bits_append, initialWord, suffix]
  have same := (parityCode_eq_iff_mod_eq m _ ⟨y,hy⟩ rfl x).mp (code_of_bits code)
  simpa only [Nat.mod_eq_of_lt hx] using same

private def Route (B j : ℕ) : Prop :=
  ∃ y, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[j] y = 9*B-1

private theorem shortened {B j y i : ℕ} (min : ∀ a < j, ¬ Route B a)
    (xp : 0 < shortcutStep^[i] y) (hi : i ≤ j) (ip : 0 < i)
    (last : shortcutStep^[j] y = 9*B-1) : B < 196609*shortcutStep^[i] y := by
  by_contra! paid
  apply min (j-i) (by omega)
  refine ⟨_,xp,paid,?_⟩
  rw [← iterate_add_apply, show j-i+i=j by omega, last]

noncomputable section

private def aSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2^n) (2^(n+1))).filter (fun x =>
    (∀ i, 0 < i → i ≤ n → 1000*2^i < 1001*3^(shortcutOddCount i x)) ∧
    999*9*196609*2^n ≤ 1000*3^(shortcutOddCount n x))

private def wSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2^n) (2^(n+1))).filter (fun x =>
    ∀ i, 0 < i → i ≤ n → 3996*2^i ≤ 9000*3^(shortcutOddCount i x))

private theorem live_word {L B : ℕ} (hL : 40 ≤ L)
    (hb : B ∈ rowZeroBand L) (i : ℕ) (hi : i ≤ L-16) :
    3996 * 2^i ≤ 9000 * 3^(shortcutOddCount i (9*B-1)) := by
  classical
  have bd := (mem_Ico.mp (mem_filter.mp hb).1)
  obtain ⟨b154,bmod,live⟩ := (mem_filter.mp hb).2
  obtain ⟨t,row⟩ : ∃ t, B=154+144*t := ⟨B/144-1,by omega⟩
  have lg : L ≤ (4*B-1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have keep (d : ℕ) (hd : d ≤ i) : 4*B-1 ≤ shortcutStep^[d] (9*B-1) := by
    have noDrop := live.2 (d+2) (by omega)
    rw [iterate_add_apply, RowZeroLiveResidual4.upper_two_steps row] at noDrop
    exact noDrop
  have floor := (band_floor L hL).trans bd.1
  have growth := prefix_growth L i (9*B-1) (by omega)
    (fun d hd => (show 2000*(L+1) ≤ 4*B-1 by omega).trans (keep d (by omega)))
  have cmp :
      (3996*2^i)*(2000*(9*B-1)) ≤
      (9000*3^(shortcutOddCount i (9*B-1)))*(2000*(9*B-1)) := calc
    _ ≤ (9000*1999*shortcutStep^[i] (9*B-1))*2^i := by
      rw [show (3996*2^i)*(2000*(9*B-1))=(3996*2000*(9*B-1))*2^i by ring]
      apply Nat.mul_le_mul_right
      have := keep i le_rfl
      omega
    _ = 9000*(1999*2^i*shortcutStep^[i] (9*B-1)) := by ring
    _ ≤ _ := by convert Nat.mul_le_mul_left 9000 growth using 1; ring
  exact Nat.le_of_mul_le_mul_right cmp (by omega)

private theorem least_route_words {L B j : ℕ} (hl : 40 ≤ L)
    (hb : B ∈ rowZeroBand L) (hj : j ≤ L-16) (hr : Route B j)
    (least : ∀ i < j, ¬ Route B i) :
    ∃ y < 2^(L-16), shortcutStep^[j] y = 9*B-1 ∧ shell j y ∈ aSet j ∧
      shell (L-16-j) (9*B-1) ∈ wSet (L-16-j) := by
  classical
  obtain ⟨y,yp,paid,last⟩ := hr
  have band := mem_Ico.mp (mem_filter.mp hb).1
  have bf := (band_floor L hl).trans band.1
  have jp : 0 < j := by
    by_contra! h
    have e : j=0 := by omega
    simp [e] at last
    omega
  have overBudget (i : ℕ) (ip : 0 < i) (ij : i ≤ j) :
      B < 196609*shortcutStep^[i] y :=
    shortened least (pos_iterate yp i) ij ip last
  have stepPaid : B < 196609*shortcutStep y := by simpa using overBudget 1 (by decide) jp
  have oneBound : 2*shortcutStep y ≤ 3*y+1 := by
    rw [shortcutStep]
    split <;> omega
  have ylarge : 2000*(L+1) ≤ y := by omega
  have input (i : ℕ) (hi : i ≤ j) : y ≤ shortcutStep^[i] y := by
    cases i with
    | zero => exact le_rfl
    | succ i => have := overBudget (i+1) (by omega) hi; omega
  have bound (i : ℕ) (hi : i ≤ j) :
      1999*2^i*shortcutStep^[i] y ≤ 2000*3^(shortcutOddCount i y)*y :=
    prefix_growth L i y (by omega) (fun d hd => ylarge.trans (input d (by omega)))
  have ysmall : y < 2^(L-16) := by
    have e : L+1 = (L-16)+17 := by omega
    rw [e,pow_add,show (2:ℕ)^17=131072 by decide] at band
    omega
  refine ⟨y,ysmall,last,mem_filter.mpr ⟨shell_mem ..,?_,?_⟩,mem_filter.mpr ⟨shell_mem ..,?_⟩⟩
  · intro i ip ij
    rw [shell_prefix ij]
    have lc : (1999*2^i)*y ≤ (2000*3^(shortcutOddCount i y))*y :=
      (Nat.mul_le_mul_left _ (input i ij)).trans (bound i ij)
    have cmp := Nat.le_of_mul_le_mul_right lc yp
    have cp : 0 < (3:ℕ)^(shortcutOddCount i y) := by positivity
    omega
  · rw [shell_prefix le_rfl]
    have growth := bound j le_rfl
    rw [last] at growth
    have cmp :
        (999*9*196609*2^j)*(2000*y) ≤
          (1000*3^(shortcutOddCount j y))*(2000*y) := calc
      _ = (999*9*(196609*y)*2000)*2^j := by ring
      _ ≤ (1000*1999*(9*B-1))*2^j := by
        apply Nat.mul_le_mul_right
        omega
      _ = 1000*(1999*2^j*(9*B-1)) := by ring
      _ ≤ _ := by convert Nat.mul_le_mul_left 1000 growth using 1; ring
    exact Nat.le_of_mul_le_mul_right cmp (by omega)
  · intro i _ hi
    rw [shell_prefix hi]
    exact live_word hl hb i (by omega)

open scoped Classical in
theorem short_routes (L : ℕ) (hL : 40 ≤ L) :
    ((rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧
      shortcutStep^[j] y = 9*B-1)).card ≤ ∑ j ∈ range (L-15), A j * W (L-16-j) := by
  classical
  let source := (rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧
    shortcutStep^[j] y = 9*B-1)
  let target := (range (L-15)).sigma fun j => (aSet j).product (wSet (L-16-j))
  have paths (B : source) : ∃ j, Route B.1 j := by
    obtain ⟨y,j,yp,paid,_,orb⟩ := (mem_filter.mp B.2).2
    exact ⟨j,y,yp,paid,orb⟩
  let j (B : source) := Nat.find (paths B)
  have words (B : source) :
      j B ≤ L-16 ∧ ∃ y < 2^(L-16), shortcutStep^[j B] y = 9*B.1-1 ∧
        shell (j B) y ∈ aSet (j B) ∧ shell (L-16-j B) (9*B.1-1) ∈ wSet (L-16-j B) := by
    have hb := (mem_filter.mp B.2).1
    obtain ⟨y,i,yp,paid,limit,orb⟩ := (mem_filter.mp B.2).2
    have small : j B ≤ L-16 := (Nat.find_min' (paths B) (show Route B.1 i from
      ⟨y,yp,paid,orb⟩)).trans limit
    exact ⟨small,least_route_words hL hb small (Nat.find_spec (paths B))
      (fun a ha => Nat.find_min (paths B) ha)⟩
  choose y hy using fun B : source => (words B).2
  let f (B : source) : target :=
    ⟨⟨j B,(shell (j B) (y B),shell (L-16-j B) (9*B.1-1))⟩,
      mem_sigma.mpr ⟨mem_range.mpr (by change j B < L-15; have := (words B).1; omega),
        mem_product.mpr ⟨(hy B).2.2.1,(hy B).2.2.2⟩⟩⟩
  have inject : Injective f := by
    intro B C eq
    have eq := congrArg Subtype.val eq
    have jc : j B = j C := congrArg Sigma.fst eq
    have pair : (shell (j B) (y B),shell (L-16-j B) (9*B.1-1)) =
        (shell (j C) (y C),shell (L-16-j C) (9*C.1-1)) :=
      congrArg (fun p : Sigma (fun _ : ℕ => ℕ × ℕ) => p.2) eq
    have lo := congrArg Prod.fst pair
    have hi := congrArg Prod.snd pair
    rw [←jc] at lo hi
    rw [←(hy B).2.1, ←(hy C).2.1, ←jc] at hi
    have same := same_ancestor (words B).1 (hy B).1 (hy C).1 lo hi
    have ob := (hy B).2.1
    have oc := (hy C).2.1
    rw [←jc,←same,ob] at oc
    apply Subtype.ext
    omega
  calc
    _ ≤ target.card := card_le_card_of_injective inject
    _ = _ := by
      dsimp [target]
      rw [card_sigma]
      apply sum_congr rfl
      intro i _
      rw [card_product, (counts_eq_cards i L).1, (counts_eq_cards (L-16-i) L).2.1]
      rfl

#print axioms prefix_growth
#print axioms short_routes

end
end CollatzConjecture.RowZeroShortRoutes
