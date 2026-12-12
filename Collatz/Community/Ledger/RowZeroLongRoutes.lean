import Collatz.Community.Ledger.RowZeroShortRoutes

/-! A least-clock long paid route has the shifted terminal test. The
clock is constrained independently by a finite upper-arm residue check. -/
namespace CollatzConjecture.RowZeroLongRoutes

open Function Finset RegistryRowZeroWordCount RegistryPhysicalWords
open FullHorizonOccupancy ParityCylinder RowZeroShortRoutes
open private Route shell shell_mem shell_prefix bits_append pos_iterate shortened band_floor
  from Collatz.Community.Ledger.RowZeroShortRoutes

private theorem residue_check : ∀ (k : Fin 16) (d : Fin 8),
    shortcutStep^[d.val+1] (89+1296*k.val) % 81 ≠ 8 := by decide

/-- Two distinct original upper addresses on an ordinary trajectory are
separated by at least nine steps. The only test is modulo 81 after the
step, with the input period 81·2^8. -/
theorem upper_spacing {B C d : ℕ} (b : B%144=10) (c : C%144=10) (dp : 0 < d)
    (orb : shortcutStep^[d] (9*B-1) = 9*C-1) : 9 ≤ d := by
  by_contra! dh
  let k := (B/144)%16
  have kp : k < 16 := Nat.mod_lt _ (by decide)
  have addr : Nat.ModEq (81*2^(0+8)) (9*B-1) (89+1296*k) := by
    have e : B = 10+144*(B/144) := by omega
    rw [e]
    have aux := Nat.mod_add_div (B/144) 16
    change (9*(10+144*(B/144))-1)%20736 = (89+1296*k)%20736
    dsimp [k]
    omega
  have h := (shortcut_trace_joint_residues (m:=81) (K:=0) (H:=8) addr
    (show d ≤ 8 by omega)).1
  rw [orb] at h
  have c81 : (9*C-1)%81=8 := by omega
  have hd : d-1 < 8 := by omega
  have fail := residue_check ⟨k,kp⟩ ⟨d-1,hd⟩
  have hs : (9*C-1)%81 = shortcutStep^[d] (89+1296*k)%81 := h
  have bad : shortcutStep^[d] (89+1296*k)%81 = 8 := hs.symm.trans c81
  exact fail (by simpa only [Fin.val_mk, show d-1+1=d by omega] using bad)

private theorem odd_split (n d y : ℕ) :
    shortcutOddCount (n+d) y =
      shortcutOddCount n y+shortcutOddCount d (shortcutStep^[n] y) := by
  rw [← bits_count, bits_append, List.count_append, bits_count, bits_count]

noncomputable section

open scoped Classical in
/-- The assigned shifted-terminal word set. -/
def shiftedSet (L : ℕ) : Finset ℕ :=
  (Ico (2^(L-16)) (2^(L-16+1))).filter (fun x =>
    (∀ i, 0 < i → i ≤ L-16 → 1000*2^i < 1001*3^(shortcutOddCount i x)) ∧
    999*9*196609*2^(L-16+17) ≤ 1000*3^(shortcutOddCount (L-16) x+17))

private theorem long_word {L B j : ℕ} (hl : 40 ≤ L)
    (hb : B ∈ rowZeroBand L) (jbig : L-16 < j) (jlim : j ≤ L+1)
    (hr : Route B j) (least : ∀ i < j, ¬ Route B i) :
    ∃ y < 2^(L-16), shortcutStep^[j] y = 9*B-1 ∧ shell (L-16) y ∈ shiftedSet L := by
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
  have ysmall : y < 2^(L-16) := by
    rw [show L+1=(L-16)+17 by omega,pow_add,show (2:ℕ)^17=131072 by decide] at band
    omega
  refine ⟨y,ysmall,last,mem_filter.mpr ⟨shell_mem ..,?_,?_⟩⟩
  · intro i ip ij
    rw [shell_prefix ij]
    have lc : (1999*2^i)*y ≤ (2000*3^(shortcutOddCount i y))*y :=
      (Nat.mul_le_mul_left _ (input i (by omega))).trans (bound i (by omega))
    have cmp := Nat.le_of_mul_le_mul_right lc yp
    have cp : 0 < (3:ℕ)^(shortcutOddCount i y) := by positivity
    omega
  · have growth := bound j le_rfl
    rw [last] at growth
    have cmp :
        (999*9*196609*2^j)*(2000*y) ≤
          (1000*3^(shortcutOddCount j y))*(2000*y) := calc
      _ = (999*9*(196609*y)*2000)*2^j := by ring
      _ ≤ (1000*1999*(9*B-1))*2^j := by apply Nat.mul_le_mul_right; omega
      _ = 1000*(1999*2^j*(9*B-1)) := by ring
      _ ≤ _ := by convert Nat.mul_le_mul_left 1000 growth using 1; ring
    have endAt := Nat.le_of_mul_le_mul_right cmp (by omega)
    rw [shell_prefix le_rfl]
    let n := L-16
    let d := n+17-j
    have eq : n+17 = j+d := by dsimp [d,n]; omega
    have qc := shortcutOddCount_le (j-n) (shortcutStep^[n] y)
    have odds : shortcutOddCount j y+d ≤ shortcutOddCount n y+17 := by
      have rwJ : j=n+(j-n) := by dsimp [n]; omega
      have split := odd_split n (j-n) y
      rw [← rwJ] at split
      dsimp [d] at *
      omega
    have z : (2:ℕ)^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
    change 999*9*196609*2^(n+17) ≤ 1000*3^(shortcutOddCount n y+17)
    rw [eq,pow_add,← Nat.mul_assoc]
    calc
      _ ≤ (1000*3^(shortcutOddCount j y))*2^d := Nat.mul_le_mul_right _ endAt
      _ ≤ (1000*3^(shortcutOddCount j y))*3^d := Nat.mul_le_mul_left _ z
      _ = 1000*3^(shortcutOddCount j y+d) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) odds)

open scoped Classical in
/-- The same domain as the assigned long-route count. -/
def longParents (L : ℕ) : Finset ℕ :=
  (rowZeroBand L).filter (fun B =>
    (∃ j ≤ L+1, Route B j) ∧ ¬ ∃ j ≤ L-16, Route B j)

private theorem parent_words {L : ℕ} (hL : 40 ≤ L) (B : longParents L) :
    ∃ j, L-16 < j ∧ j ≤ L+1 ∧ ∃ y < 2^(L-16),
      shortcutStep^[j] y = 9*B.1-1 ∧ shell (L-16) y ∈ shiftedSet L := by
  classical
  obtain ⟨hb, ⟨i, il, existsRoute⟩, noShort⟩ := mem_filter.mp B.2
  let j := Nat.find (show ∃ j, Route B.1 j from ⟨i, existsRoute⟩)
  have path : Route B.1 j := Nat.find_spec _
  have small : j ≤ L+1 := (Nat.find_min' _ existsRoute).trans il
  have large : L-16 < j := by
    by_contra! h
    exact noShort ⟨j,h,path⟩
  exact ⟨j,large,small,long_word hL hb large small path (fun a ha => Nat.find_min _ ha)⟩

private theorem parent_profile {L B : ℕ} (hb : B ∈ longParents L) : B%144=10 := by
  classical
  have band := (mem_filter.mp hb).1
  exact (mem_filter.mp band).2.2.1

/-- Keeping a single clock bit suffices to make the long-route encoding
injective. The exact untagged bound would need an extra argument. -/
theorem long_routes_le_twice (L : ℕ) (hL : 40 ≤ L) :
    (longParents L).card ≤ 2*(shiftedSet L).card := by
  classical
  choose j jbig jlim y ysmall orbit good using fun B : longParents L => parent_words hL B
  let tag (B : longParents L) : Bool := decide (j B ≤ L-16+8)
  let target := (shiftedSet L).product (univ : Finset Bool)
  let f (B : longParents L) : target :=
    ⟨(shell (L-16) (y B),tag B),mem_product.mpr ⟨good B,mem_univ _⟩⟩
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
    have val := congrArg Prod.fst e
    have tags := congrArg Prod.snd e
    change shell (L-16) (y B) = shell (L-16) (y C) at val
    have hx : y B = y C := by
      change 2^(L-16)+y B%2^(L-16)=2^(L-16)+y C%2^(L-16) at val
      rw [Nat.mod_eq_of_lt (ysmall B),Nat.mod_eq_of_lt (ysmall C)] at val
      omega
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
  calc
    _ ≤ target.card := card_le_card_of_injective inj
    _ = _ := by dsimp [target]; rw [card_product]; simp [Nat.mul_comm]

#print axioms upper_spacing
#print axioms long_routes_le_twice

end
end CollatzConjecture.RowZeroLongRoutes
