import Collatz.Community.Ledger.RowZeroLongRoutes

/-! Encode the early/late clock by toggling the highest payer bit on early routes. -/
namespace CollatzConjecture.RowZeroLongRoutesExact

open Function Finset RegistryRowZeroWordCount RegistryPhysicalWords
open FullHorizonOccupancy ParityCylinder RowZeroShortRoutes RowZeroLongRoutes
open private Route shell shell_mem shell_prefix pos_iterate shortened band_floor
  from Collatz.Community.Ledger.RowZeroShortRoutes
open private odd_split parent_profile from Collatz.Community.Ledger.RowZeroLongRoutes

private def move (H y : ℕ) (early : Bool) : ℕ :=
  if early then (if y < H then y+H else y-H) else y

private theorem recover {H y z : ℕ} {b c : Bool} (hp : 0 < H)
    (yl : 2*H ≤ 6*y) (yu : 3*y < 4*H) (zl : 2*H ≤ 6*z) (zu : 3*z < 4*H)
    (eq : move H y b = move H z c) : y=z ∧ b=c := by
  cases b <;> cases c <;> by_cases hy : y < H <;> by_cases hz : z < H <;>
    simp [move,hy,hz] at eq ⊢ <;> omega

private theorem move_prefix {k i y : ℕ} (hi : i ≤ k) (b : Bool) :
    shortcutOddCount i (move (2^k) y b) = shortcutOddCount i y := by
  have period (x : ℕ) : shortcutOddCount i (x+2^k) = shortcutOddCount i x := by
    rw [← shell_prefix (x:=x+2^k) hi,← shell_prefix (x:=x) hi]
    simp [shell]
  cases b with
  | false => rfl
  | true =>
    by_cases h : y < 2^k
    · simpa [move,h] using period y
    · simp [move,h]
      have p := period (y-2^k)
      rw [Nat.sub_add_cancel (by omega)] at p
      exact p.symm

private theorem one_loss {n y : ℕ} (hn : 0 < n) (b : Bool) :
    shortcutOddCount n y ≤ shortcutOddCount n (move (2^(n-1)) y b)+1 := by
  have a := odd_split (n-1) 1 y
  have c := odd_split (n-1) 1 (move (2^(n-1)) y b)
  rw [show n-1+1=n by omega] at a c
  rw [move_prefix le_rfl] at c
  have := shortcutOddCount_le 1 (shortcutStep^[n-1] y)
  omega

private theorem terminal_prefix {n k : ℕ}
    (endAt : 999*9*196609*2^(n+17) ≤ 1000*3^(k+17)) :
    1000*2^n < 1001*3^k := by
  rw [pow_add,pow_add] at endAt
  norm_num at endAt
  have h : 0 < (2:ℕ)^n := by positivity
  omega

private theorem extension {n j y : ℕ} (jn : n ≤ j) (jl : j ≤ n+17)
    (endAt : 999*9*196609*2^j ≤ 1000*3^(shortcutOddCount j y))
    (f : ℕ) (slack : f*2^(n+17-j) ≤ 3^(n+17-j)) :
    f*(999*9*196609*2^(n+17)) ≤ 1000*3^(shortcutOddCount n y+17) := by
  let d := n+17-j
  have eq : n+17=j+d := by dsimp [d]; omega
  have qc := shortcutOddCount_le (j-n) (shortcutStep^[n] y)
  have u := odd_split n (j-n) y
  rw [show n+(j-n)=j by omega] at u
  have odds : shortcutOddCount j y+d ≤ shortcutOddCount n y+17 := by dsimp [d]; omega
  calc
    _ = (999*9*196609*2^j)*(f*2^d) := by rw [eq,pow_add]; ring
    _ ≤ (1000*3^(shortcutOddCount j y))*3^d := Nat.mul_le_mul endAt slack
    _ = 1000*3^(shortcutOddCount j y+d) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) odds)

noncomputable section

private theorem long_code {L B j : ℕ} (hl : 40 ≤ L)
    (hb : B ∈ rowZeroBand L) (jbig : L-16 < j) (jlim : j ≤ L+1)
    (hr : Route B j) (least : ∀ i < j, ¬ Route B i) :
    ∃ y, 2*2^(L-16-1) ≤ 6*y ∧ 3*y < 4*2^(L-16-1) ∧
      shortcutStep^[j] y = 9*B-1 ∧
      shell (L-16) (move (2^(L-16-1)) y (decide (j ≤ L-16+8))) ∈ shiftedSet L := by
  classical
  obtain ⟨y,yp,paid,last⟩ := hr
  have band := mem_Ico.mp (mem_filter.mp hb).1
  have bf := (band_floor L hl).trans band.1
  have jp : 0 < j := by omega
  have overBudget (i : ℕ) (ip : 0 < i) (ij : i ≤ j) :
      B < 196609*shortcutStep^[i] y :=
    shortened least (pos_iterate yp i) ij ip last
  have stepPaid : B < 196609*shortcutStep y := by simpa using overBudget 1 (by decide) jp
  have oneBound : 2*shortcutStep y ≤ 3*y+1 := by rw [shortcutStep]; split <;> omega
  have ylarge : 2000*(L+1) ≤ y := by omega
  have input (i : ℕ) (hi : i ≤ j) : y ≤ shortcutStep^[i] y := by
    cases i with
    | zero => exact le_rfl
    | succ i => have := overBudget (i+1) (by omega) hi; omega
  have bound (i : ℕ) (hi : i ≤ j) :
      1999*2^i*shortcutStep^[i] y ≤ 2000*3^(shortcutOddCount i y)*y :=
    prefix_growth L i y (by omega) (fun d hd => ylarge.trans (input d (by omega)))
  let n := L-16
  change n < j at jbig
  let H := 2^(n-1)
  have hn : 24 ≤ n := by dsimp [n]; omega
  have he : 2^n=2*H := by
    dsimp [H]
    conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  have bot : 65536*2^n ≤ B := by
    have v := band.1
    rw [show L=(L-16)+16 by omega,pow_add] at v
    simpa [n,Nat.mul_comm] using v
  have top : B < 131072*2^n := by
    have v := band.2
    rw [show L+1=(L-16)+17 by omega,pow_add] at v
    simpa [n,Nat.mul_comm] using v
  have hH : 4 ≤ H := by
    change 2^2 ≤ 2^(n-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have yl : 2*H ≤ 6*y := by omega
  have yu : 3*y < 4*H := by omega
  let b := decide (j ≤ n+8)
  let z := move H y b
  refine ⟨y,yl,yu,last,mem_filter.mpr ⟨shell_mem ..,?_⟩⟩
  have growth := bound j le_rfl
  rw [last] at growth
  have cmp :
      (999*9*196609*2^j)*(2000*y) ≤
        (1000*3^(shortcutOddCount j y))*(2000*y) := calc
    _ = (999*9*(196609*y)*2000)*2^j := by ring
    _ ≤ (1000*1999*(9*B-1))*2^j := by apply Nat.mul_le_mul_right; omega
    _ = 1000*(1999*2^j*(9*B-1)) := by ring
    _ ≤ _ := by convert Nat.mul_le_mul_left 1000 growth using 1; ring
  have endAt := Nat.le_of_mul_le_mul_right cmp (by omega)
  have full : 999*9*196609*2^(n+17) ≤ 1000*3^(shortcutOddCount n z+17) := by
    by_cases early : j ≤ n+8
    · let d := n+17-j
      have de : 3 ≤ d := by dsimp [d]; omega
      have slack : 3*2^d ≤ 3^d := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le de
        rw [ht,pow_add,pow_add]
        have h : (2:ℕ)^t ≤ 3^t := Nat.pow_le_pow_left (by decide) _
        norm_num
        omega
      have strong := extension (y:=y) (by omega : n ≤ j) (by dsimp [n]; omega) endAt 3 slack
      have loss := one_loss (y:=y) (by omega : 0 < n) b
      have odds : shortcutOddCount n y+17 ≤ (shortcutOddCount n z+17)+1 := by
        change shortcutOddCount n y ≤ shortcutOddCount n z+1 at loss
        omega
      have coeff := Nat.pow_le_pow_right (n:=3) (by decide) odds
      rw [Nat.pow_succ 3 (shortcutOddCount n z+17)] at coeff
      omega
    · have base := extension (y:=y) (by omega : n ≤ j) (by dsimp [n]; omega) endAt 1
          (by simpa using (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (n+17-j)))
      simpa [z,move,b,early] using base
  constructor
  · intro i ip ij
    change i ≤ n at ij
    rw [shell_prefix ij]
    by_cases e : i=n
    · subst i
      exact terminal_prefix full
    · rw [show shortcutOddCount i z=shortcutOddCount i y from move_prefix (by omega : i ≤ n-1) b]
      have lc : (1999*2^i)*y ≤ (2000*3^(shortcutOddCount i y))*y :=
        (Nat.mul_le_mul_left _ (input i (by omega))).trans (bound i (by omega))
      have cmp := Nat.le_of_mul_le_mul_right lc yp
      have cp : 0 < (3:ℕ)^(shortcutOddCount i y) := by positivity
      omega
  · rw [shell_prefix le_rfl]
    exact full

private theorem parent_codes {L : ℕ} (hL : 40 ≤ L) (B : longParents L) :
    ∃ j, L-16 < j ∧ j ≤ L+1 ∧ ∃ y, 2*2^(L-16-1) ≤ 6*y ∧ 3*y < 4*2^(L-16-1) ∧
      shortcutStep^[j] y = 9*B.1-1 ∧ shell (L-16) (move (2^(L-16-1)) y (decide (j ≤ L-16+8))) ∈ shiftedSet L := by
  classical
  obtain ⟨hb, ⟨i, il, existsRoute⟩, noShort⟩ := mem_filter.mp B.2
  let j := Nat.find (show ∃ j, Route B.1 j from ⟨i, existsRoute⟩)
  have path : Route B.1 j := Nat.find_spec _
  have small : j ≤ L+1 := (Nat.find_min' _ existsRoute).trans il
  have large : L-16 < j := by
    by_contra! h
    exact noShort ⟨j,h,path⟩
  exact ⟨j,large,small,long_code hL hb large small path (fun a ha => Nat.find_min _ ha)⟩


theorem card_long_parents (L : ℕ) (hL : 40 ≤ L) :
    (longParents L).card ≤ (shiftedSet L).card := by
  classical
  choose j jbig jlim y yl yu orbit good using fun B : longParents L => parent_codes hL B
  let tag (B : longParents L) : Bool := decide (j B ≤ L-16+8)
  let H := 2^(L-16-1)
  have he : 2^(L-16)=2*H := by
    dsimp [H]
    conv_lhs => rw [show L-16=L-16-1+1 by omega,pow_succ]
    omega
  have hp : 0 < H := by dsimp [H]; positivity
  let f (B : longParents L) : shiftedSet L :=
    ⟨shell (L-16) (move H (y B) (tag B)),good B⟩
  have sameClock {B C : longParents L} (eq : y B = y C) (tags : tag B = tag C)
      (ord : j B ≤ j C) : j B = j C := by
    by_contra ne
    have d : 0 < j C-j B := by omega
    have path : shortcutStep^[j C-j B] (9*B.1-1)=9*C.1-1 := by
      rw [←orbit B,←iterate_add_apply,show j C-j B+j B=j C by omega,eq,orbit C]
    have space := upper_spacing (parent_profile B.2) (parent_profile C.2) d path
    have common : j B ≤ L-16+8 ↔ j C ≤ L-16+8 := by
      dsimp [tag] at tags
      simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp tags)
    have bb := jbig B
    have cl := jlim C
    by_cases h : j B ≤ L-16+8
    · have h' := common.mp h
      omega
    · have h' : ¬ j C ≤ L-16+8 := fun hc => h (common.mpr hc)
      omega
  have inj : Injective f := by
    intro B C eq
    have e := congrArg Subtype.val eq
    have small (P : longParents L) : move H (y P) (tag P) < 2^(L-16) := by
      have v : 3*y P < 4*H := yu P
      cases h : tag P <;> by_cases a : y P < H <;> simp [move,h,a] <;> omega
    change 2^(L-16)+move H (y B) (tag B)%2^(L-16) =
      2^(L-16)+move H (y C) (tag C)%2^(L-16) at e
    rw [Nat.mod_eq_of_lt (small B),Nat.mod_eq_of_lt (small C)] at e
    obtain ⟨hx,tags⟩ := recover hp (yl B) (yu B) (yl C) (yu C) (Nat.add_left_cancel e)
    have jc : j B = j C := by
      rcases le_total (j B) (j C) with h | h
      · exact sameClock hx tags h
      · exact (sameClock hx.symm tags.symm h).symm
    have ob := orbit B
    rw [hx,jc,orbit C] at ob
    apply Subtype.ext
    have bp := parent_profile B.2
    have cp := parent_profile C.2
    omega
  exact card_le_card_of_injective inj

private theorem paid_iff (B t : ℕ) :
    (∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ t ∧ shortcutStep^[j] y = 9*B-1) ↔
      ∃ j ≤ t, Route B j := by
  constructor
  · rintro ⟨y,j,yp,p,lim,last⟩
    exact ⟨j,lim,y,yp,p,last⟩
  · rintro ⟨j,lim,y,yp,p,last⟩
    exact ⟨y,j,yp,p,lim,last⟩

open scoped Classical in
open RegistryRowZeroWordCount FullHorizonOccupancy in
theorem long_routes (L : ℕ) (hL : 40 ≤ L) :
  ((rowZeroBand L).filter (fun B => (∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L+1 ∧ shortcutStep^[j] y = 9*B-1) ∧
      ¬ ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧ shortcutStep^[j] y = 9*B-1)).card ≤
    ((Finset.Ico (2^(L-16)) (2^(L-16+1))).filter (fun x =>
      (∀ i, 0 < i → i ≤ L-16 → 1000*2^i < 1001*3^(shortcutOddCount i x)) ∧
      999*9*196609*2^(L-16+17) ≤ 1000*3^(shortcutOddCount (L-16) x + 17))).card := by
  classical
  simp_rw [paid_iff]
  exact card_long_parents L hL

#print axioms long_routes
end
end CollatzConjecture.RowZeroLongRoutesExact
