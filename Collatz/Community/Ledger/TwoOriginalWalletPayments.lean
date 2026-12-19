import Collatz.Community.Ledger.VariablePrefixWallet
import Collatz.Community.Ledger.HardSquareReceiptFamily

/-! # Two disjoint original-wallet payments from a given parent

Everything uses the original sparse set `S`, the original rank `V` (`V C = C` on `S`), the
original `Below` and the physical price 196609, through `VariablePrefixWallet.original_callback`.

* Dyadic tail and ternary run (row zero). For `C = 72154+34992s` and `y = 270271+131072s`:
  if `2^20 ∣ 3C+2`, then `T^20 C = (3C+2)/2^20` is a positive vertex with `196609·T^20 C ≤ C`;
  if `3^34 ∣ y+1`, then `y+1 = 3^34 q`, the positive vertex `2^34 q-1` reaches `y` by 34 odd
  shortcuts, `196609·(2^34 q-1) ≤ C`, and `T^16 y = T^3 (9C-1)`. Hence `accepts C J` for `J ≥ 20`.
  The live row-zero parents of the CRT progression `s ≡ 195858442368754417607 (mod 2^16·3^34)`
  number at least `#S(X)/(18822·24·2^206)` for every `X ≥ 2^201`.
* Center 19. For `C ≡ 133898 (mod 2^19)`, `C ≡ 19 (mod 3^32)` and `w = (C-19)/3^32`, the mates
  `3^33 w-1` and `3^31 w-1` meet `C` at clock 19 and `9C-1` at clock 17. Their pure odd runs
  start at the wallet values `2^33 w-1` and `2^31 w-1`, both priced below `C`. Hence `accepts C J`
  for `J ≥ 19`. Every parent of paper row 1866 is `≡ 1706762 (mod 2^24)`; its live parents with
  `C ≡ 19 (mod 3^32)` number at least `#S(X)/(18822·24·2^180)` for every `X ≥ 2^175`.
* Both populations lie in `TernaryMeetWallet.Remaining` (outside the 117-cylinder, clock 24 and
  the center-1 test), are disjoint, and leave `VariablePrefixWallet.Remaining`. `StepOnS` is
  equivalent to the original callbacks on the old remaining set minus both classes. -/

namespace CollatzConjecture.TwoOriginalWalletPayments

open Function Finset TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open HardSquareReceiptFamily (parentAt origin small)
open OneFamilyChainEndToEnd (StepOnS V)

/-! ## Shared arithmetic -/

private theorem halveOnce (y : ℕ) : shortcutStep (2*y) = y := by
  unfold shortcutStep
  rw [if_pos (even_two_mul y)]
  omega

private theorem halveIter (k x : ℕ) : shortcutStep^[k] (2^k*x) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply, show 2^(k+1)*x = 2*(2^k*x) by ring, halveOnce, ih]

private theorem size_eq {n : ℕ} (pos : 0 < n) : n.size = n.log2+1 :=
  Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))

/-- The paper's binary-length survival test is exactly full-horizon liveness. -/
theorem drops_of_live {n : ℕ} (live : Live n) : drops n n.size n = false := by
  rw [size_eq live.1]
  exact (live_iff_drops live.1).mp live

/-! ## 1. Row zero: a lower dyadic tail and a reverse ternary run -/

/-- The fourth lower shortcut of `C = 72154+34992s` is `(3C+2)/16`. -/
theorem lower_clock (s : ℕ) : shortcutStep^[4] (parentAt s) = 13529+6561*s := by
  unfold parentAt
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^4 ∣ 34992)]
  rfl

private theorem tail_arith {s q : ℕ} (h : 3*(72154+34992*s)+2 = 1048576*q) :
    0 < q ∧ 196609*q ≤ 72154+34992*s ∧ 13529+6561*s = 65536*q := by
  omega

/-- Lower dyadic tail: when `2^20 ∣ 3C+2` the twentieth lower shortcut is the positive vertex
`(3C+2)/2^20`, and it lies in the original wallet. -/
theorem lower_tail {s : ℕ} (dyadic : 2^20 ∣ 3*parentAt s+2) :
    0 < (3*parentAt s+2)/2^20 ∧ 196609*((3*parentAt s+2)/2^20) ≤ parentAt s ∧
      shortcutStep^[20] (parentAt s) = (3*parentAt s+2)/2^20 := by
  obtain ⟨q,hq⟩ := dyadic
  have hq' : 3*(72154+34992*s)+2 = 1048576*q := by
    rw [show (2:ℕ)^20 = 1048576 by norm_num] at hq
    exact hq
  obtain ⟨pos,fee,form⟩ := tail_arith hq'
  have form' : 13529+6561*s = 2^16*q := by
    rw [show (2:ℕ)^16 = 65536 by norm_num]
    exact form
  have quot : (3*parentAt s+2)/2^20 = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q (by norm_num)
  have tail : shortcutStep^[20] (parentAt s) = q :=
    calc shortcutStep^[20] (parentAt s)
        = shortcutStep^[16] (shortcutStep^[4] (parentAt s)) :=
          Function.iterate_add_apply shortcutStep 16 4 (parentAt s)
      _ = shortcutStep^[16] (2^16*q) := congrArg (shortcutStep^[16]) ((lower_clock s).trans form')
      _ = q := halveIter 16 q
  rw [quot]
  exact ⟨pos,fee,tail⟩

private theorem run_positive {q : ℕ} (qpos : 0 < q) : 0 < 2^34*q-1 := by
  rw [show (2:ℕ)^34 = 17179869184 by norm_num]
  omega

private theorem run_price {s q : ℕ} (hq : 270271+131072*s+1 = 16677181699666569*q) :
    196609*(17179869184*q-1) ≤ 72154+34992*s := by
  have key : 196609*17179869184*(270271+131072*s+1) ≤ 16677181699666569*(72154+34992*s) := by
    clear hq
    omega
  apply Nat.le_of_mul_le_mul_left ?_ (show 0 < 16677181699666569 by norm_num)
  calc 16677181699666569*(196609*(17179869184*q-1))
      ≤ 16677181699666569*(196609*(17179869184*q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = 196609*17179869184*(16677181699666569*q) := by ring
    _ = 196609*17179869184*(270271+131072*s+1) := by rw [hq]
    _ ≤ 16677181699666569*(72154+34992*s) := key

/-- Reverse ternary run: when `3^34 ∣ y+1`, write `y+1 = 3^34 q`. The positive vertex `2^34 q-1`
reaches `y` by 34 odd shortcuts, is priced below `C`, and `y` meets the upper arm. -/
theorem upper_run {s : ℕ} (ternary : 3^34 ∣ small s+1) :
    ∃ q, 0 < q ∧ small s+1 = 3^34*q ∧ 0 < 2^34*q-1 ∧ 196609*(2^34*q-1) ≤ parentAt s ∧
      shortcutStep^[34] (2^34*q-1) = small s ∧
      shortcutStep^[16] (small s) = shortcutStep^[3] (9*parentAt s-1) := by
  obtain ⟨q,hq⟩ := ternary
  have qpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hq' : 270271+131072*s+1 = 16677181699666569*q := by
    rw [show (3:ℕ)^34 = 16677181699666569 by norm_num] at hq
    exact hq
  have c := HardSquareReceiptFamily.clocks s
  refine ⟨q,qpos,hq,run_positive qpos,?_,?_,?_⟩
  · rw [show (2:ℕ)^34 = 17179869184 by norm_num]
    exact run_price hq'
  · rw [(ResistantTwoBlockNative.Price.odd_run_exact 34 q qpos).2, ← hq, Nat.add_sub_cancel]
  · rw [c.2.1]
    exact c.1.symm

/-- Both arms reach actual positive vertices priced inside the original wallet. -/
theorem rowZero_vertices {s : ℕ} (dyadic : 2^20 ∣ 3*parentAt s+2) (ternary : 3^34 ∣ small s+1) :
    (∃ y, 0 < y ∧ 196609*y ≤ parentAt s ∧ shortcutStep^[20] (parentAt s) = y) ∧
    (∃ z, 0 < z ∧ 196609*z ≤ parentAt s ∧
      shortcutStep^[16] (shortcutStep^[34] z) = shortcutStep^[3] (9*parentAt s-1)) := by
  obtain ⟨pos,fee,tail⟩ := lower_tail dyadic
  obtain ⟨q,_,_,zpos,price,run,meet⟩ := upper_run ternary
  exact ⟨⟨_,pos,fee,tail⟩,⟨_,zpos,price,by rw [run]; exact meet⟩⟩

/-- The executable two-arm test at the original rank accepts every such parent. -/
theorem rowZero_accepts {s J : ℕ} (clock : 20 ≤ J) (dyadic : 2^20 ∣ 3*parentAt s+2)
    (ternary : 3^34 ∣ small s+1) : VariablePrefixWallet.accepts (parentAt s) J = true := by
  obtain ⟨pos,fee,tail⟩ := lower_tail dyadic
  obtain ⟨q,_,shape,_,price,_,meet⟩ := upper_run ternary
  have lo : VariablePrefixWallet.arm (parentAt s) J (parentAt s) = true :=
    VariablePrefixWallet.arm_of_prefix (j:=20) (r:=0) (e:=0) (w:=(3*parentAt s+2)/2^20+1)
      clock (Nat.zero_le _) pos tail (by rw [pow_zero, one_mul])
      (by rw [pow_zero, one_mul, Nat.add_sub_cancel]; exact fee)
  have hi : VariablePrefixWallet.arm (parentAt s) J (9*parentAt s-1) = true :=
    VariablePrefixWallet.arm_of_prefix (j:=3) (r:=16) (e:=34) (w:=q)
      (Nat.le_trans (by decide) clock) (Nat.le_trans (by decide) clock)
      (Nat.lt_of_lt_of_le (by decide : 0 < 270271) (Nat.le_add_right _ _)) meet.symm shape price
  simp only [VariablePrefixWallet.accepts, lo, hi, Bool.and_self]

/-- The physical callback on row zero at the original rank, wallet and Below. -/
theorem rowZero_callback {s : ℕ} (active : S (parentAt s)) (dyadic : 2^20 ∣ 3*parentAt s+2)
    (ternary : 3^34 ∣ small s+1) {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (parentAt s)) : Q P (parentAt s) :=
  VariablePrefixWallet.original_callback active (rowZero_accepts (J:=20) le_rfl dyadic ternary) hp below

/-- The CRT progression `s = 195858442368754417607 + 2^16·3^34·u`. -/
abbrev zeroCofactor (u : ℕ) : ℕ := 195858442368754417607+1092955779869348265984*u

theorem zero_divisibility (u : ℕ) :
    2^20 ∣ 3*parentAt (zeroCofactor u)+2 ∧ 3^34 ∣ small (zeroCofactor u)+1 :=
  ⟨⟨19607959600546230071+109418989131512359209*u, by unfold parentAt zeroCofactor; ring⟩,
    ⟨1539322304+8589934592*u, by unfold small zeroCofactor; ring⟩⟩

/-- A genuine row-zero parent of the dyadic/ternary class, with its row-zero source live. -/
def RowZeroPaid (C : ℕ) : Prop :=
  ∃ s, C = parentAt s ∧ Live (origin s) ∧ 2^20 ∣ 3*C+2 ∧ 3^34 ∣ small s+1

private theorem zero_profile (s : ℕ) : (72154+34992*s) % 144 = 10 ∧ 154 ≤ 72154+34992*s := by
  omega

theorem rowZero_sparse {s : ℕ} (live : Live (origin s)) : S (parentAt s) := by
  have eq : 4*parentAt s-1 = origin s := (HardSquareReceiptFamily.paper_coordinates s).2.2.symm
  apply TriplingMersenneSupport.sparse_of_row_zero _ (zero_profile s).1 (zero_profile s).2
  rw [eq]
  exact drops_of_live live

theorem rowZero_paid {C : ℕ} (mem : RowZeroPaid C) :
    S C ∧ ∀ J, 20 ≤ J → VariablePrefixWallet.accepts C J = true := by
  obtain ⟨s,rfl,live,dyadic,ternary⟩ := mem
  exact ⟨rowZero_sparse live,fun J clock => rowZero_accepts clock dyadic ternary⟩

private theorem zero_phase_arith {s : ℕ} (d : 1048576 ∣ 3*(72154+34992*s)+2) :
    (72154+34992*s) % 1048576 = 699050 := by
  omega

theorem rowZero_phase {C : ℕ} (mem : RowZeroPaid C) : C % 1048576 = 699050 := by
  obtain ⟨s,rfl,-,dyadic,-⟩ := mem
  rw [show (2:ℕ)^20 = 1048576 by norm_num] at dyadic
  exact zero_phase_arith dyadic

/-- Counted parents up to `X`. -/
noncomputable def rowZeroUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter RowZeroPaid

theorem mem_rowZeroUpTo {C X : ℕ} : C ∈ rowZeroUpTo X ↔ 1 ≤ C ∧ C ≤ X ∧ RowZeroPaid C := by
  unfold rowZeroUpTo
  simp only [mem_filter, mem_Icc, and_assoc]

private theorem zero_bounds : AffinePhysicalShare.Bounds 27413914461469818323905191 22 (3^41) 67 114
    6853478615367454580976298 38244708649188234523312128 201 := by
  refine ⟨⟨18236498188585393201,by norm_num⟩,?_,by decide,by decide,by decide,by decide⟩
  have good : ∀ i : Fin 23, 2^i.val ≤ shortcutSlope i.val 27413914461469818323905191 := by
    decide +kernel
  exact fun i size => good ⟨i,by omega⟩

/-- The genuine row-zero CRT population is a positive share of the original sparse set. -/
theorem rowZero_share (X : ℕ) (large : 2^201 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^206*(rowZeroUpTo X).card := by
  apply AffinePhysicalShare.sparse_share_finset zero_bounds _ _ large
    ((by decide : 51208120046 ≤ 2^201).trans large)
  intro u live pos cap
  have par : 6853478615367454580976298+38244708649188234523312128*u = parentAt (zeroCofactor u) := by
    unfold parentAt zeroCofactor
    ring
  have src : 27413914461469818323905191+(2^22*3^41)*u = origin (zeroCofactor u) := by
    unfold origin zeroCofactor
    ring
  rw [par] at pos cap ⊢
  rw [src] at live
  obtain ⟨d,t⟩ := zero_divisibility u
  exact mem_rowZeroUpTo.mpr ⟨pos,cap,zeroCofactor u,rfl,live,d,t⟩

theorem rowZero_subset (X : ℕ) : rowZeroUpTo X ⊆ SymmetricShare.sparseUpTo X := by
  intro C h
  obtain ⟨p,q,r⟩ := mem_rowZeroUpTo.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,q⟩,(rowZero_paid r).1⟩

/-! ## 2. Center 19 -/

/-- `w = (C-19)/3^32`. -/
def centerW (C : ℕ) : ℕ := (C-19)/3^32

/-- The class `C ≡ 133898 (mod 2^19)`, `C ≡ 19 (mod 3^32)` is one residue mod `2^19·3^32`. -/
theorem center_repr {C : ℕ} (dyadic : C % 2^19 = 133898) (ternary : C % 3^32 = 19) :
    ∃ b, C = 788154342025297791754+971516248772754014208*b := by
  have cop : Nat.Coprime (2^19) (3^32) := Nat.Coprime.pow 19 32 (by norm_num)
  have h1 : C ≡ 788154342025297791754 [MOD 2^19] := by
    show C % 2^19 = 788154342025297791754 % 2^19
    rw [dyadic]
    norm_num
  have h2 : C ≡ 788154342025297791754 [MOD 3^32] := by
    show C % 3^32 = 788154342025297791754 % 3^32
    rw [ternary]
    norm_num
  have h : C % (2^19*3^32) = 788154342025297791754 % (2^19*3^32) :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h1,h2⟩
  norm_num at h
  have split := Nat.mod_add_div C 971516248772754014208
  rw [h] at split
  exact ⟨C/971516248772754014208,split.symm⟩

private theorem low_meet (b : ℕ) :
    shortcutStep^[19] (2364463026075893375204+2914548746318262042624*b) =
      shortcutStep^[19] (788154342025297791754+971516248772754014208*b) := by
  have l : shortcutStep^[19] (2364463026075893375204+2914548746318262042624*b) =
      9863053585105855583+12157665459056928801*b := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^19 ∣ 2914548746318262042624)]
    rfl
  have r : shortcutStep^[19] (788154342025297791754+971516248772754014208*b) =
      9863053585105855583+12157665459056928801*b := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^19 ∣ 971516248772754014208)]
    rfl
  rw [l,r]

private theorem high_meet (b : ℕ) :
    shortcutStep^[17] (262718114008432597244+323838749590918004736*b) =
      shortcutStep^[17] (7093389078227680125785+8743646238954786127872*b) := by
  have l : shortcutStep^[17] (262718114008432597244+323838749590918004736*b) =
      118356643021270266992+145891985508683145612*b := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^17 ∣ 323838749590918004736)]
    rfl
  have r : shortcutStep^[17] (7093389078227680125785+8743646238954786127872*b) =
      118356643021270266992+145891985508683145612*b := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^17 ∣ 8743646238954786127872)]
    rfl
  rw [l,r]

/-- The two prospective wallet values `2^33 w-1` and `2^31 w-1` run to the mates `3^33 w-1` and
`3^31 w-1`, which meet `C` at clock 19 and `9C-1` at clock 17; both are priced below `C`. -/
theorem center_wallets {C : ℕ} (dyadic : C % 2^19 = 133898) (ternary : C % 3^32 = 19) :
    0 < centerW C ∧ C = 3^32*centerW C+19 ∧
    0 < 3^33*centerW C-1 ∧ 0 < 3^31*centerW C-1 ∧
    0 < 2^33*centerW C-1 ∧ 0 < 2^31*centerW C-1 ∧
    shortcutStep^[33] (2^33*centerW C-1) = 3^33*centerW C-1 ∧
    shortcutStep^[31] (2^31*centerW C-1) = 3^31*centerW C-1 ∧
    shortcutStep^[19] (3^33*centerW C-1) = shortcutStep^[19] C ∧
    shortcutStep^[17] (3^31*centerW C-1) = shortcutStep^[17] (9*C-1) ∧
    196609*(2^33*centerW C-1) ≤ C ∧ 196609*(2^31*centerW C-1) ≤ C := by
  obtain ⟨b,rfl⟩ := center_repr dyadic ternary
  clear dyadic ternary
  have w : centerW (788154342025297791754+971516248772754014208*b) = 425335+524288*b := by
    unfold centerW
    rw [show (3:ℕ)^32 = 1853020188851841 by norm_num]
    omega
  rw [w]
  have wpos : 0 < 425335+524288*b := by omega
  have e32 : (3:ℕ)^32 = 1853020188851841 := by norm_num
  have e33 : (3:ℕ)^33 = 5559060566555523 := by norm_num
  have e31 : (3:ℕ)^31 = 617673396283947 := by norm_num
  have f33 : (2:ℕ)^33 = 8589934592 := by norm_num
  have f31 : (2:ℕ)^31 = 2147483648 := by norm_num
  refine ⟨wpos,?_,?_,?_,?_,?_,(ResistantTwoBlockNative.Price.odd_run_exact 33 _ wpos).2,
    (ResistantTwoBlockNative.Price.odd_run_exact 31 _ wpos).2,?_,?_,?_,?_⟩
  · rw [e32]; omega
  · rw [e33]; omega
  · rw [e31]; omega
  · rw [f33]; omega
  · rw [f31]; omega
  · rw [show 3^33*(425335+524288*b)-1 = 2364463026075893375204+2914548746318262042624*b by
      rw [e33]; omega]
    exact low_meet b
  · rw [show 3^31*(425335+524288*b)-1 = 262718114008432597244+323838749590918004736*b by
      rw [e31]; omega,
      show 9*(788154342025297791754+971516248772754014208*b)-1 =
        7093389078227680125785+8743646238954786127872*b by omega]
    exact high_meet b
  · rw [f33]; omega
  · rw [f31]; omega

/-- The executable two-arm test at the original rank accepts the whole center-19 class. -/
theorem center_accepts {C J : ℕ} (clock : 19 ≤ J) (dyadic : C % 2^19 = 133898)
    (ternary : C % 3^32 = 19) : VariablePrefixWallet.accepts C J = true := by
  obtain ⟨_,_,z1,z2,_,_,_,_,meet19,meet17,fee33,fee31⟩ := center_wallets dyadic ternary
  have lo : VariablePrefixWallet.arm C J C = true :=
    VariablePrefixWallet.arm_of_prefix (j:=19) (r:=19) (e:=33) (w:=centerW C) clock clock z1
      meet19.symm (Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_sub_pos z1))) fee33
  have hi : VariablePrefixWallet.arm C J (9*C-1) = true :=
    VariablePrefixWallet.arm_of_prefix (j:=17) (r:=17) (e:=31) (w:=centerW C)
      (Nat.le_trans (by decide) clock) (Nat.le_trans (by decide) clock)
      z2 meet17.symm (Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_sub_pos z2))) fee31
  simp only [VariablePrefixWallet.accepts, lo, hi, Bool.and_self]

/-- The physical callback on the center-19 class at the original rank, wallet and Below. -/
theorem center_callback {C : ℕ} (active : S C) (dyadic : C % 2^19 = 133898)
    (ternary : C % 3^32 = 19) {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P C) : Q P C :=
  VariablePrefixWallet.original_callback active (center_accepts (J:=19) le_rfl dyadic ternary) hp below

/-! ### Paper row 1866 -/

def row1866 : RequestRay := ⟨721659,497664,437914378,301989888⟩

open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

set_option maxRecDepth 120000 in
theorem paper_row1866 : paperRequests[1866]? = some row1866 := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 1866 = 2+1864 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

theorem row1866_mem : row1866 ∈ paperRequests := List.mem_of_getElem? paper_row1866

/-- The fixed safe suffix: every parent of row 1866 is `1706762 (mod 2^24)`. -/
private theorem row1866_arith (t : ℕ) : (437914378+301989888*t) % 16777216 = 1706762 ∧
    (437914378+301989888*t) % 524288 = 133898 ∧ (437914378+301989888*t) % 144 = 10 := by
  omega

theorem row1866_suffix (t : ℕ) : parent row1866 t % 2^24 = 1706762 := by
  show (437914378+301989888*t) % 2^24 = 1706762
  rw [show (2:ℕ)^24 = 16777216 by norm_num]
  exact (row1866_arith t).1

theorem row1866_dyadic (t : ℕ) : parent row1866 t % 2^19 = 133898 := by
  show (437914378+301989888*t) % 2^19 = 133898
  rw [show (2:ℕ)^19 = 524288 by norm_num]
  exact (row1866_arith t).2.1

theorem row1866_sparse {t : ℕ} (live : Live (source row1866 t)) : S (parent row1866 t) := by
  show sparse Nat.size paperRequests (parent row1866 t) = true
  exact sparse_of_request row1866_mem (by decide) (row1866_arith t).2.2 (drops_of_live live)

/-- A live parent of paper row 1866 at center 19. -/
def CenterNineteen (C : ℕ) : Prop :=
  ∃ t, C = parent row1866 t ∧ Live (source row1866 t) ∧ C % 3^32 = 19

theorem center_paid {C : ℕ} (mem : CenterNineteen C) :
    S C ∧ C % 2^24 = 1706762 ∧ ∀ J, 19 ≤ J → VariablePrefixWallet.accepts C J = true := by
  obtain ⟨t,rfl,live,ternary⟩ := mem
  exact ⟨row1866_sparse live,row1866_suffix t,
    fun J clock => center_accepts clock (row1866_dyadic t) ternary⟩

noncomputable def centerUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter CenterNineteen

theorem mem_centerUpTo {C X : ℕ} : C ∈ centerUpTo X ↔ 1 ≤ C ∧ C ≤ X ∧ CenterNineteen C := by
  unfold centerUpTo
  simp only [mem_filter, mem_Icc, and_assoc]

private theorem center_ternary_arith (u : ℕ) :
    (16332414322389362019082+62177039921456256909312*u) % 1853020188851841 = 19 := by
  omega

private theorem center_bounds : AffinePhysicalShare.Bounds 26914989422882859771 11 (3^35) 57 97
    16332414322389362019082 62177039921456256909312 175 := by
  refine ⟨⟨25015772549499853,by norm_num⟩,?_,by decide,by decide,by decide,by decide⟩
  have good : ∀ i : Fin 12, 2^i.val ≤ shortcutSlope i.val 26914989422882859771 := by
    decide +kernel
  exact fun i size => good ⟨i,by omega⟩

/-- The true row-1866 population at center 19 is a positive share of the original sparse set. -/
theorem center_share (X : ℕ) (large : 2^175 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^180*(centerUpTo X).card := by
  apply AffinePhysicalShare.sparse_share_finset center_bounds _ _ large
    ((by decide : 51208120046 ≤ 2^175).trans large)
  intro u live pos cap
  have par : 16332414322389362019082+62177039921456256909312*u =
      parent row1866 (54082653000583+205891132094649*u) := by
    show _ = 437914378+301989888*(54082653000583+205891132094649*u)
    ring
  have src : 26914989422882859771+(2^11*3^35)*u = source row1866 (54082653000583+205891132094649*u) := by
    show _ = 721659+497664*(54082653000583+205891132094649*u)
    ring
  rw [src] at live
  refine mem_centerUpTo.mpr ⟨pos,cap,_,par,live,?_⟩
  rw [show (3:ℕ)^32 = 1853020188851841 by norm_num]
  exact center_ternary_arith u

theorem center_subset (X : ℕ) : centerUpTo X ⊆ SymmetricShare.sparseUpTo X := by
  intro C h
  obtain ⟨p,q,r⟩ := mem_centerUpTo.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,q⟩,(center_paid r).1⟩

/-! ## 3. Outside the old 117-cylinder, clock-24 and center-1 policy -/

private theorem cylinder_residue {C : ℕ} (paid : SourcePriceOriginalWallet.PaidCylinder C) :
    C % 16777216 = 3121066 := by
  have small : C ≡ 3121066 [MOD 16777216] :=
    (paid.of_dvd (by decide : 16777216 ∣ SourcePriceOriginalWallet.modulus)).trans (by decide)
  exact small

private theorem center_one_fails {C : ℕ} (shallow : ¬ 3^3 ∣ C-1) :
    TernaryMeetWallet.accepts C = false := by
  cases h : TernaryMeetWallet.accepts C with
  | false => rfl
  | true =>
    exact absurd (dvd_trans (pow_dvd_pow 3 (by decide : 3 ≤ 29))
      ((TernaryMeetWallet.accepts_iff C).mp h).1) shallow

private def zeroBase24 (i : ℕ) := 699050+1048576*i

private theorem zero_clock_order : ∀ i : Fin 16,
    shortcutStep^[24] (zeroBase24 i) < shortcutStep^[24] (9*zeroBase24 i-1) ∧
    shortcutSlope 24 (zeroBase24 i) ≤ 9*shortcutSlope 24 (9*zeroBase24 i-1) := by decide +kernel

/-- On `C ≡ 699050 (mod 2^20)` the lower clock-24 endpoint stays strictly below the upper one. -/
theorem rowZero_misses24 {C : ℕ} (phase : C%1048576=699050) : ¬DirectedClock24.Hit C := by
  let k := C/1048576
  let i : Fin 16 := ⟨k%16,Nat.mod_lt _ (by decide)⟩
  let t := k/16
  have pieces : C=zeroBase24 i+2^24*t := by dsimp [zeroBase24,i,k,t]; omega
  have positive : 0<zeroBase24 i := by dsimp [zeroBase24]; omega
  have up : 9*C-1=(9*zeroBase24 i-1)+2^24*(9*t) := by omega
  obtain ⟨strict,slopes⟩ := zero_clock_order i
  have slope := Nat.mul_le_mul_right t slopes
  rw [Nat.mul_comm 9 _,Nat.mul_assoc] at slope
  intro hit
  change shortcutStep^[24] C=shortcutStep^[24] (9*C-1) at hit
  rw [up,pieces,shortcutIterate_add_pow,shortcutIterate_add_pow] at hit
  omega

/-- On the safe suffix `1706762 (mod 2^24)` the clock-24 endpoints never meet. -/
theorem center_misses24 {C : ℕ} (suffix : C % 2^24 = 1706762) : ¬DirectedClock24.Hit C := by
  rw [show (2:ℕ)^24 = 16777216 by norm_num] at suffix
  obtain ⟨t,rfl⟩ : ∃ t, C = 1706762+16777216*t := ⟨C/16777216,by omega⟩
  have up : 9*(1706762+16777216*t)-1 = 15360857+150994944*t := by omega
  have lo : shortcutStep^[24] (1706762+16777216*t) = 54067+531441*t := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 16777216)]
    rfl
  have hi : shortcutStep^[24] (15360857+150994944*t) = 18022+177147*t := by
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^24 ∣ 150994944)]
    rfl
  unfold DirectedClock24.Hit
  rw [up,lo,hi]
  omega

private theorem zero_shallow (s : ℕ) : ¬ 27 ∣ 72154+34992*s-1 := by
  omega

private theorem two_residues {C : ℕ} (h : C % 16777216 = 3121066) (p : C % 1048576 = 699050) :
    False := by
  omega

theorem rowZero_outside {C : ℕ} (mem : RowZeroPaid C) : TernaryMeetWallet.Remaining C := by
  have phase := rowZero_phase mem
  obtain ⟨s,rfl,live,-,-⟩ := mem
  refine ⟨⟨rowZero_sparse live,fun paid => two_residues (cylinder_residue paid) phase,
    rowZero_misses24 phase⟩,center_one_fails ?_⟩
  rw [show (3:ℕ)^3 = 27 by norm_num]
  exact zero_shallow s

private theorem suffix_not_cylinder {C : ℕ} (h : C % 16777216 = 3121066)
    (p : C % 16777216 = 1706762) : False := by
  omega

private theorem center_shallow {C : ℕ} (t : C % 1853020188851841 = 19) : ¬ 27 ∣ C-1 := by
  omega

theorem center_outside {C : ℕ} (mem : CenterNineteen C) : TernaryMeetWallet.Remaining C := by
  obtain ⟨active,suffix,-⟩ := center_paid mem
  obtain ⟨t,-,-,ternary⟩ := mem
  have suffix' : C % 16777216 = 1706762 := by
    rw [show (2:ℕ)^24 = 16777216 by norm_num] at suffix
    exact suffix
  refine ⟨⟨active,fun paid => suffix_not_cylinder (cylinder_residue paid) suffix',
    center_misses24 suffix⟩,center_one_fails ?_⟩
  rw [show (3:ℕ)^3 = 27 by norm_num]
  rw [show (3:ℕ)^32 = 1853020188851841 by norm_num] at ternary
  exact center_shallow ternary

/-- Both classes are paid by the landed variable-prefix test at the binary length. -/
private theorem phase_large {C : ℕ} (p : C % 1048576 = 699050) : 524288 ≤ C := by
  omega

private theorem suffix_large {C : ℕ} (q : C % 16777216 = 1706762) : 262144 ≤ C := by
  omega

theorem rowZero_leaves {C : ℕ} (mem : RowZeroPaid C) : ¬VariablePrefixWallet.Remaining C := by
  intro rest
  have long : 19 < C.size := Nat.lt_size.mpr (by
    rw [show (2:ℕ)^19 = 524288 by norm_num]
    exact phase_large (rowZero_phase mem))
  have hit := (rowZero_paid mem).2 C.size long
  rw [rest.2] at hit
  exact Bool.false_ne_true hit

theorem center_leaves {C : ℕ} (mem : CenterNineteen C) : ¬VariablePrefixWallet.Remaining C := by
  intro rest
  obtain ⟨-,suffix,paid⟩ := center_paid mem
  rw [show (2:ℕ)^24 = 16777216 by norm_num] at suffix
  have long : 18 < C.size := Nat.lt_size.mpr (by
    rw [show (2:ℕ)^18 = 262144 by norm_num]
    exact suffix_large suffix)
  have hit := paid C.size long
  rw [rest.2] at hit
  exact Bool.false_ne_true hit

private theorem phases_differ {C : ℕ} (p : C % 1048576 = 699050) (q : C % 16777216 = 1706762) :
    False := by
  omega

private theorem suffix_dyadic {C : ℕ} (q : C % 16777216 = 1706762) : C % 524288 = 133898 := by
  omega

theorem gains_disjoint (X : ℕ) : Disjoint (rowZeroUpTo X) (centerUpTo X) := by
  rw [Finset.disjoint_left]
  intro C a b
  have p := rowZero_phase (mem_rowZeroUpTo.mp a).2.2
  have q := (center_paid (mem_centerUpTo.mp b).2.2).2.1
  rw [show (2:ℕ)^24 = 16777216 by norm_num] at q
  exact phases_differ p q

/-! ## 4. Aggregation, remaining parents and the restricted callbacks -/

noncomputable def oldUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter TernaryMeetWallet.Remaining

noncomputable def newUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter VariablePrefixWallet.Remaining

theorem mem_oldUpTo {C X : ℕ} : C ∈ oldUpTo X ↔ 1 ≤ C ∧ C ≤ X ∧ TernaryMeetWallet.Remaining C := by
  unfold oldUpTo
  simp only [mem_filter, mem_Icc, and_assoc]

theorem mem_newUpTo {C X : ℕ} : C ∈ newUpTo X ↔ 1 ≤ C ∧ C ≤ X ∧ VariablePrefixWallet.Remaining C := by
  unfold newUpTo
  simp only [mem_filter, mem_Icc, and_assoc]

/-- The parents left after the variable-prefix wallet, plus the two disjoint new gains, fit in
the older remaining set (after the 117-cylinder, clock-24 and center-1 policies). -/
theorem remaining_count (X : ℕ) :
    (newUpTo X).card+(rowZeroUpTo X).card+(centerUpTo X).card ≤ (oldUpTo X).card := by
  classical
  have d1 : Disjoint (newUpTo X) (rowZeroUpTo X) := by
    rw [Finset.disjoint_left]
    intro C a b
    exact rowZero_leaves (mem_rowZeroUpTo.mp b).2.2 (mem_newUpTo.mp a).2.2
  have d2 : Disjoint (newUpTo X ∪ rowZeroUpTo X) (centerUpTo X) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_,gains_disjoint X⟩
    rw [Finset.disjoint_left]
    intro C a b
    exact center_leaves (mem_centerUpTo.mp b).2.2 (mem_newUpTo.mp a).2.2
  have sub : newUpTo X ∪ rowZeroUpTo X ∪ centerUpTo X ⊆ oldUpTo X := by
    intro C h
    rw [Finset.mem_union,Finset.mem_union] at h
    apply mem_oldUpTo.mpr
    rcases h with (a|b)|c
    · obtain ⟨p,q,r⟩ := mem_newUpTo.mp a
      exact ⟨p,q,r.1⟩
    · obtain ⟨p,q,r⟩ := mem_rowZeroUpTo.mp b
      exact ⟨p,q,rowZero_outside r⟩
    · obtain ⟨p,q,r⟩ := mem_centerUpTo.mp c
      exact ⟨p,q,center_outside r⟩
  calc (newUpTo X).card+(rowZeroUpTo X).card+(centerUpTo X).card
      = (newUpTo X ∪ rowZeroUpTo X ∪ centerUpTo X).card := by
        rw [Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1]
    _ ≤ (oldUpTo X).card := Finset.card_le_card sub

/-- Two disjoint gains at one cutoff, each a positive share of the original sparse set. -/
theorem two_disjoint_gains (X : ℕ) (large : 2^201 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^206*(rowZeroUpTo X).card ∧
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^180*(centerUpTo X).card ∧
    Disjoint (rowZeroUpTo X) (centerUpTo X) ∧
    (newUpTo X).card+(rowZeroUpTo X).card+(centerUpTo X).card ≤ (oldUpTo X).card :=
  ⟨rowZero_share X large,center_share X ((by decide : (2:ℕ)^175 ≤ 2^201).trans large),
    gains_disjoint X,remaining_count X⟩

/-- The two arithmetic classes, without the counting restriction to a live paper source. -/
def RowZeroTail (C : ℕ) : Prop := ∃ s, C = parentAt s ∧ 2^20 ∣ 3*C+2 ∧ 3^34 ∣ small s+1

def CenterClass (C : ℕ) : Prop := C % 2^19 = 133898 ∧ C % 3^32 = 19

/-- The older remaining set minus both new classes. -/
def Restricted (C : ℕ) : Prop := TernaryMeetWallet.Remaining C ∧ ¬RowZeroTail C ∧ ¬CenterClass C

/-- `StepOnS` is equivalent to the original callbacks on the restricted remaining parents. -/
theorem step_iff_restricted : StepOnS ↔ DirectedClock24.OriginalCallbacks Restricted := by
  rw [TernaryMeetWallet.old_step_iff_remaining]
  constructor
  · exact fun h P hp C pos mem => h P hp C pos mem.1
  · intro h P hp C pos old below
    by_cases a : RowZeroTail C
    · obtain ⟨s,rfl,d,t⟩ := a
      exact rowZero_callback old.1.1 d t hp below
    · by_cases b : CenterClass C
      · exact center_callback old.1.1 b.1 b.2 hp below
      · exact h P hp C pos ⟨old,a,b⟩ below

noncomputable def restrictedUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter Restricted

theorem mem_restrictedUpTo {C X : ℕ} : C ∈ restrictedUpTo X ↔ 1 ≤ C ∧ C ≤ X ∧ Restricted C := by
  unfold restrictedUpTo
  simp only [mem_filter, mem_Icc, and_assoc]

/-- The restricted callbacks omit both counted gains from the older remaining set. -/
theorem restricted_count (X : ℕ) :
    (restrictedUpTo X).card+(rowZeroUpTo X).card+(centerUpTo X).card ≤ (oldUpTo X).card := by
  classical
  have d1 : Disjoint (restrictedUpTo X) (rowZeroUpTo X) := by
    rw [Finset.disjoint_left]
    intro C a b
    obtain ⟨s,e,_,d,t⟩ := (mem_rowZeroUpTo.mp b).2.2
    exact (mem_restrictedUpTo.mp a).2.2.2.1 ⟨s,e,d,t⟩
  have d2 : Disjoint (restrictedUpTo X ∪ rowZeroUpTo X) (centerUpTo X) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_,gains_disjoint X⟩
    rw [Finset.disjoint_left]
    intro C a b
    have m := (mem_centerUpTo.mp b).2.2
    obtain ⟨-,suffix,-⟩ := center_paid m
    obtain ⟨-,-,-,ternary⟩ := m
    apply (mem_restrictedUpTo.mp a).2.2.2.2
    refine ⟨?_,ternary⟩
    rw [show (2:ℕ)^24 = 16777216 by norm_num] at suffix
    rw [show (2:ℕ)^19 = 524288 by norm_num]
    exact suffix_dyadic suffix
  have sub : restrictedUpTo X ∪ rowZeroUpTo X ∪ centerUpTo X ⊆ oldUpTo X := by
    intro C h
    rw [Finset.mem_union,Finset.mem_union] at h
    apply mem_oldUpTo.mpr
    rcases h with (a|b)|c
    · obtain ⟨p,q,r⟩ := mem_restrictedUpTo.mp a
      exact ⟨p,q,r.1⟩
    · obtain ⟨p,q,r⟩ := mem_rowZeroUpTo.mp b
      exact ⟨p,q,rowZero_outside r⟩
    · obtain ⟨p,q,r⟩ := mem_centerUpTo.mp c
      exact ⟨p,q,center_outside r⟩
  calc (restrictedUpTo X).card+(rowZeroUpTo X).card+(centerUpTo X).card
      = (restrictedUpTo X ∪ rowZeroUpTo X ∪ centerUpTo X).card := by
        rw [Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1]
    _ ≤ (oldUpTo X).card := Finset.card_le_card sub

/-! ## 5. The two concrete witnesses -/

/-- `159832313212120392674224810 = 72154+34992·4567681561846147481543` is a counted row-zero parent. -/
theorem witness_rowZero : RowZeroPaid 159832313212120392674224810 := by
  refine ⟨4567681561846147481543,by unfold parentAt; norm_num,?_,by decide,by decide⟩
  exact (live_iff_drops (by decide)).mpr (by decide +kernel)

/-- `5363557847567627456219914` is a live parent of row 1866 at center 19 (cofactor
`17760720013140397`). -/
theorem witness_center : CenterNineteen 5363557847567627456219914 := by
  refine ⟨17760720013140397,by show _ = 437914378+301989888*17760720013140397; norm_num,?_,by decide⟩
  exact (live_iff_drops (by decide)).mpr (by decide +kernel)

#print axioms lower_tail
#print axioms upper_run
#print axioms rowZero_accepts
#print axioms rowZero_callback
#print axioms rowZero_share
#print axioms center_wallets
#print axioms center_accepts
#print axioms center_callback
#print axioms paper_row1866
#print axioms center_share
#print axioms rowZero_outside
#print axioms center_outside
#print axioms remaining_count
#print axioms two_disjoint_gains
#print axioms step_iff_restricted
#print axioms restricted_count
#print axioms witness_rowZero
#print axioms witness_center

end CollatzConjecture.TwoOriginalWalletPayments
