import Collatz.Community.Ledger.SourcePriceFamilySupport
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.SourcePriceOriginalRankGap

/-! Two ordinary trajectories from a second dyadic lift of the deleted
row with parent base 171946. Three successive two-step laps give a
factor of two in the available original-wallet margin. -/
namespace CollatzConjecture.SourcePriceSecondLift

open Function hiding eval
open SourcePriceDeletionFamily TriplingOneFamilySparseRequests

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
open private eval tick eval_iterate tower_lower survives_of_prefix high_solution base_mod from Collatz.Community.Ledger.SourcePriceDeletionFamily

private theorem phase (h z : ℕ) (heq : (2:ℕ)^h = 1+10460353203*z) :
    10460353203*(4183019*z)+4183019 = 4183019*2^h := by
  rw [heq]
  omega

private theorem power_split (h d : ℕ) (hd : d ≤ h) :
    (2:ℕ)^h = 2^d * 2^(h-d) := by
  rw [← pow_add, Nat.add_sub_of_le hd]

private abbrev lowerSeed : ℕ × ℕ := (8155462999978,14089640214528)
private abbrev upperSeed : ℕ × ℕ := (73399166999801,126806761930752)

private theorem lowerTrace :
    (∀ i : Fin 31, (tick^[i.val] lowerSeed).2 % 2 = 0) ∧
      tick^[31] lowerSeed = (6054733991,10460353203) := by decide +kernel

private theorem upperTrace :
    (∀ i : Fin 19, (tick^[i.val] upperSeed).2 % 2 = 0) ∧
      tick^[19] upperSeed = (24800190423041,42845606719488) := by decide +kernel

private theorem heads (h z : ℕ) (hh : 15 ≤ h) (heq : (2:ℕ)^h = 1+10460353203*z) :
    shortcutStep^[31] (parentAt (4183019*z)) = 1+4183019*2^(h-15) ∧
    shortcutStep^[19] (9*parentAt (4183019*z)-1) = 1+4183019*2^(h-3) := by
  let s := 4183019*z
  have eq : 10460353203*s+4183019 = 4183019*2^h := phase h z heq
  have two : (2:ℕ)^h = 32768 * 2^(h-15) := power_split h 15 hh
  have cong : 10460353203*s+4183019 ≡ 10460353203*18967+4183019 [MOD 32768] := by
    change (10460353203*s+4183019)%32768 = (10460353203*18967+4183019)%32768
    rw [eq, two, show 4183019*(32768*2^(h-15))=32768*(4183019*2^(h-15)) by ring]
    simp
  have cancel := Nat.ModEq.add_right_cancel' 4183019 cong
  have residue := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 32768 10460353203) cancel
  let j := s/32768
  have sform : s = 18967+32768*j := by
    change s%32768 = 18967%32768 at residue
    have small : 18967%32768 = 18967 := by decide
    rw [small] at residue
    exact (Nat.mod_add_div s 32768).symm.trans (by rw [residue])
  have lo : parentAt s = eval lowerSeed j := by
    rw [sform]
    change 171946+429981696*(18967+32768*j) = 8155462999978+14089640214528*j
    ring
  have up : 9*parentAt s-1 = eval upperSeed j := by
    rw [sform]
    change 9*(171946+429981696*(18967+32768*j))-1 = 73399166999801+126806761930752*j
    omega
  have suffix : 4183019*2^(h-15) = 6054733990+10460353203*j := by
    rw [sform, two] at eq
    omega
  have uppow : (2:ℕ)^(h-3) = 4096 * 2^(h-15) := by
    calc
      _ = 2^12 * 2^((h-3)-12) := power_split _ _ (by omega)
      _ = _ := by rw [show h-3-12=h-15 by omega, show (2:ℕ)^12=4096 by decide]
  change shortcutStep^[31] (parentAt s) = _ ∧ shortcutStep^[19] (9*parentAt s-1) = _
  constructor
  · rw [lo, eval_iterate lowerSeed j 31 (fun i hi => lowerTrace.1 ⟨i,hi⟩),
      lowerTrace.2, suffix]
    change 6054733991+10460353203*j = _
    omega
  · rw [up, eval_iterate upperSeed j 19 (fun i hi => upperTrace.1 ⟨i,hi⟩),
      upperTrace.2, uppow, show 4183019*(4096*2^(h-15))=4096*(4183019*2^(h-15)) by ring,
      suffix]
    change 24800190423041+42845606719488*j = _
    omega

private theorem negative_center_steps {w t : ℕ} (phase_w : 3*w+5 = 4*t) :
    shortcutStep w = 2*(t-1) ∧ shortcutStep (shortcutStep w) = t-1 := by
  have odd : ¬ Even w := by rw [Nat.even_iff]; omega
  have first : shortcutStep w = 2*(t-1) := by rw [shortcutStep, ite_eq_right odd]; omega
  have even : Even (2*(t-1)) := by exact ⟨t-1, by omega⟩
  refine ⟨first, ?_⟩
  rw [first, shortcutStep, ite_eq_left even]
  omega

private theorem past_source {w t n : ℕ} (scale : 3*w+5=4*t)
    (before : 4*n≤3*w+1) : n≤t-1 := by omega

private theorem source_head (h z : ℕ) (hh : 2 ≤ h) (heq : (2:ℕ)^h = 1+10460353203*z) :
    let s := 4183019*z
    shortcutStep^[25] (sourceAt s) = 4183019*2^(h-2)-1 ∧
      sourceAt s ≤ shortcutStep^[24] (sourceAt s) ∧ sourceAt s ≤ shortcutStep^[25] (sourceAt s) := by
  let s := 4183019*z
  let w := 1394338+3486784401*s
  let t := 4183019*2^(h-2)
  have phase_w : 3*w+5 = 4*t := by
    calc
      _ = 10460353203*s+4183019 := by dsimp only [w]; ring
      _ = 4183019*2^h := phase h z heq
      _ = _ := by rw [power_split h 2 hh]; dsimp only [t]; ring
  have difference : 3*w+1 = 4*sourceAt s+922411+2306626227*s := by
    dsimp only [w, sourceAt]
    ring
  have safe : sourceAt s ≤ t-1 := by
    apply past_source phase_w
    rw [difference]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨first,second⟩ := negative_center_steps phase_w
  have i24 : shortcutStep^[24] (sourceAt s) = shortcutStep w := by
    rw [show (24:ℕ)=1+23 by decide, iterate_add_apply, deleted_endpoint] <;> rfl
  have i25 : shortcutStep^[25] (sourceAt s) = shortcutStep (shortcutStep w) := by
    rw [show (25:ℕ)=2+23 by decide, iterate_add_apply, deleted_endpoint] <;> rfl
  change shortcutStep^[25] (sourceAt s) = t-1 ∧
    sourceAt s ≤ shortcutStep^[24] (sourceAt s) ∧ sourceAt s ≤ shortcutStep^[25] (sourceAt s)
  rw [i24, i25, second, first]
  exact ⟨rfl, safe.trans (Nat.le_mul_of_pos_left _ (by decide)), safe⟩

/-- The deleted source is live for its entire natural bit-length horizon. -/
theorem source_survives (h z : ℕ) (hh : 2 ≤ h) (heq : (2:ℕ)^h = 1+10460353203*z) :
    let n := sourceAt (4183019*z)
    drops n (Nat.size n) n = false := by
  let s := 4183019*z
  change drops (sourceAt s) (Nat.size (sourceAt s)) (sourceAt s) = false
  obtain ⟨enter, safe24, safe25⟩ := source_head h z hh heq
  change shortcutStep^[25] (sourceAt s) = 4183019*2^(h-2)-1 at enter
  have cash : Nat.size (sourceAt s) ≤ h+23 := by
    apply Nat.size_le.mpr
    rw [pow_add,heq]
    norm_num [sourceAt,s]
    omega
  apply survives_of_prefix
  intro i hi
  by_cases small : i≤23
  · exact deleted_prefix s i small
  · by_cases middle : i=24
    · simpa only [middle] using safe24
    · have move : i = i-25+25 := by omega
      rw [move, iterate_add_apply, enter]
      rw [enter] at safe25
      exact safe25.trans (tower_lower 4183019 (h-2) (i-25) (by decide) (by omega))

theorem cofinal_parameters (bound precision : ℕ) :
    ∃ h z : ℕ, precision ≤ h ∧ bound < parentAt (4183019*z) ∧ 2^h = 1+10460353203*z := by
  obtain ⟨h,z,large,above,eq⟩ := high_solution (3^(20+1)) (2*3^20) bound precision
    (by decide) (by decide) (base_mod 20)
  exact ⟨h,z,large,by unfold parentAt; omega,eq⟩

open TriplingLegacyHeightCap TriplingBandWalletWalks

private theorem full_lap (v : ℕ) :
    shortcutStep^[2] (1+4*v) = 1+3*v := by
  change shortcutStep (shortcutStep (1+4*v)) = _
  have odd : ¬Even (1+4*v) := by rw [Nat.even_iff]; omega
  have first : shortcutStep (1+4*v) = 2*(1+3*v) := by
    rw [shortcutStep, ite_eq_right odd]
    omega
  have even : Even (2*(1+3*v)) := by exact ⟨1+3*v, by omega⟩
  rw [first, shortcutStep, ite_eq_left even]
  omega

private theorem laps (v r : ℕ) :
    shortcutStep^[2*r] (1+2^(2*r)*v) = 1+3^r*v := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    have expand : 2*(r+1) = 2*r+2 := by omega
    rw [expand, pow_add, iterate_add_apply]
    have entry : (2:ℕ)^(2*r)*2^2*v = 4*(2^(2*r)*v) := by ring
    rw [entry, full_lap, show 3*(2^(2*r)*v) = 2^(2*r)*(3*v) by ring, ih]
    rw [pow_succ]
    ring

private theorem tail_at (e r v : ℕ) (hr : 2*r≤e) :
    shortcutStep^[2*r] (1+v*2^e) = 1+3^r*v*2^(e-2*r) := by
  have shift : v*2^e=2^(2*r)*(v*2^(e-2*r)) := by
    calc
      _ = v*(2^(2*r)*2^(e-2*r)) := congrArg (v*·) (power_split e (2*r) hr)
      _ = _ := by ring
  rw [shift, laps]
  ring

private theorem batch_halves (m u : ℕ) (hu : 0<u) :
    2^m*(1+3^(3*m)*u) ≤ 1+2^(6*m)*u := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (2:ℕ) m, show 3*(m+1)=3*m+3 by omega,
      show 6*(m+1)=6*m+6 by omega, pow_add (3:ℕ), pow_add (2:ℕ)]
    calc
      _ = 2*(2^m*(1+3^(3*m)*(27*u))) := by ring
      _ ≤ 2*(1+2^(6*m)*(27*u)) := Nat.mul_le_mul_left _ (ih _ (by omega))
      _ = 2*(1+27*(2^(6*m)*u)) := by ring
      _ ≤ 1+64*(2^(6*m)*u) := by
        have pos : 0 < 2^(6*m)*u := Nat.mul_pos (by positivity) hu
        omega
      _ = _ := by ring

private theorem price_le (B v shift k : ℕ) (vp : 0<v)
    (coordinate : 1594323*B+870626 = 2^shift*v)
    (margin : (1594323*196609+870626)+1594323*196609*3^k ≤ 2^shift) :
    196609*(1+3^k*v) ≤ B := by
  have coeff : 1594323*196609+870626 ≤ (1594323*196609+870626)*v :=
    Nat.le_mul_of_pos_right _ vp
  have bound : 1594323*(196609*(1+3^k*v))+870626 ≤ 1594323*B+870626 := by
    calc
      _ = (1594323*196609+870626)+(1594323*196609*3^k)*v := by ring
      _ ≤ (1594323*196609+870626)*v+(1594323*196609*3^k)*v :=
        Nat.add_le_add_right coeff _
      _ = ((1594323*196609+870626)+1594323*196609*3^k)*v := by ring
      _ ≤ 2^shift*v := Nat.mul_le_mul_right v margin
      _ = _ := coordinate.symm
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right bound) (by decide)

private theorem pay_at_tail (B h d k m : ℕ)
    (space : d+6*m≤h) (center : 1594323*B+870626 = 4183019*2^(h+16))
    (margin : (1594323*196609+870626)+1594323*196609*3^k ≤ 2^(d+16)) :
    196609*2^m*(1+3^(k+3*m)*4183019*2^(h-d-6*m)) ≤ B := by
  let v := 4183019*2^(h-d)
  let u := 3^k*4183019*2^(h-d-6*m)
  have vp : 0<v := by dsimp [v]; positivity
  have up : 0<u := by dsimp [u]; positivity
  have coordinate : 1594323*B+870626 = 2^(d+16)*v := by
    rw [center, power_split (h+16) (d+16) (by omega), show h+16-(d+16)=h-d by omega]
    dsimp [v]
    ring
  have paid := price_le B v (d+16) k vp coordinate margin
  have here : 1+3^(k+3*m)*4183019*2^(h-d-6*m) = 1+3^(3*m)*u := by
    rw [pow_add]
    dsimp [u]
    ring
  have earlier : 1+2^(6*m)*u = 1+3^k*v := by
    dsimp [u,v]
    conv_rhs => rw [power_split (h-d) (6*m) (by omega)]
    ring
  have reduction := batch_halves m u up
  rw [earlier] at reduction
  rw [here, mul_assoc]
  exact (Nat.mul_le_mul_left 196609 reduction).trans paid

private theorem center_eq (h z : ℕ) (heq : (2:ℕ)^h=1+10460353203*z) :
    1594323*parentAt (4183019*z)+870626 = 4183019*2^(h+16) := by
  rw [pow_add,heq]
  norm_num [parentAt]
  omega

/-- The two forward hits are within the original binary horizon.
Each additional batch of six shortcuts doubles the available price margin. -/
theorem affordable_hits (h z m : ℕ) (precision : 97+6*m ≤ h)
    (heq : (2:ℕ)^h=1+10460353203*z) :
    let B := parentAt (4183019*z)
    ∃ l u, l ≤ horizon B ∧ u ≤ horizon B ∧
      0 < shortcutStep^[l] B ∧ 0 < shortcutStep^[u] (9*B-1) ∧
      196609*2^m*(shortcutStep^[l] B) ≤ B ∧
      196609*2^m*(shortcutStep^[u] (9*B-1)) ≤ B := by
  let B := parentAt (4183019*z)
  have big : (2:ℕ)^(h+16) ≤ B := by
    rw [pow_add,heq]
    norm_num [B,parentAt]
    omega
  have Bpos : 0<B := by dsimp [B,parentAt]; omega
  have clk : h+16 ≤ horizon B :=
    ((Nat.le_log2 (by omega : B ≠ 0)).mpr big).trans (Nat.le_succ _)
  obtain ⟨lo, hi⟩ := heads h z (by omega) heq
  have l : shortcutStep^[67+6*m] B = 1+3^(18+3*m)*4183019*2^(h-51-6*m) := by
    rw [show 67+6*m=2*(18+3*m)+31 by omega, iterate_add_apply,
      show shortcutStep^[31] B = _ from lo, tail_at _ _ _ (by omega),
      show h-15-2*(18+3*m)=h-51-6*m by omega]
  have u : shortcutStep^[113+6*m] (9*B-1) = 1+3^(47+3*m)*4183019*2^(h-97-6*m) := by
    rw [show 113+6*m=2*(47+3*m)+19 by omega, iterate_add_apply,
      show shortcutStep^[19] (9*B-1) = _ from hi, tail_at _ _ _ (by omega),
      show h-3-2*(47+3*m)=h-97-6*m by omega]
  have lc : 67+6*m ≤ horizon B := (by omega : 67+6*m ≤ h+16).trans clk
  have uc : 113+6*m ≤ horizon B := (by omega : 113+6*m ≤ h+16).trans clk
  refine ⟨67+6*m,113+6*m,lc,uc,?_,?_,?_,?_⟩
  · rw [l]
    omega
  · rw [u]
    omega
  · rw [l]
    exact pay_at_tail B h 51 18 m (by omega) (center_eq h z heq) (by decide +kernel)
  · rw [u]
    exact pay_at_tail B h 97 47 m precision (center_eq h z heq) (by decide +kernel)

/-- Both comparisons use the actual parent's original rank and replay cap. -/
theorem join_replay (h z : ℕ) (precision : 97 ≤ h) (heq : (2:ℕ)^h=1+10460353203*z) :
    let B := parentAt (4183019*z)
    TriplingOrbitComponentResidual.Join B (TriplingSingleGraphResidual.replayCap B) := by
  let B := parentAt (4183019*z)
  have Bpos : 0<B := by dsimp [B,parentAt]; omega
  have Blarge : ¬ B < 196609 := by
    have precedes : (2:ℕ)^97 ≤ 2^h := Nat.pow_le_pow_right (by decide) precision
    rw [heq] at precedes
    have zpos : 0<z := by
      by_contra! zero
      have zzero : z=0 := by omega
      rw [zzero] at precedes
      norm_num at precedes
    dsimp [B,parentAt]
    omega
  obtain ⟨l,u,lc,uc,lp,up,lf,uf⟩ := affordable_hits h z 0 (by omega) heq
  change l ≤ horizon B at lc
  change u ≤ horizon B at uc
  change 0 < shortcutStep^[l] B at lp
  change 0 < shortcutStep^[u] (9*B-1) at up
  have lowerFee : 196609*(shortcutStep^[l] B) ≤ B := by simpa using lf
  have upperFee : 196609*(shortcutStep^[u] (9*B-1)) ≤ B := by simpa using uf
  have lower : WalletPath B (heightCap B) B := walletPath_of_paid_prefix Bpos lp lowerFee
    (Or.inl (TriplingHorizonBandWallet.prefix_at_horizon lc (by omega)))
  have upper : WalletPath B (heightCap B) (9*B-1) :=
    walletPath_of_paid_prefix (by omega) up upperFee
      (Or.inl (TriplingHorizonBandWallet.prefix_at_horizon uc (by omega)))
  change TriplingOrbitComponentResidual.Join B (TriplingSingleGraphResidual.replayCap B)
  simpa only [TriplingSingleGraphResidual.replayCap, ite_eq_right Blarge] using
    join_of_walletPaths lower upper

open TriplingMersenneSupport
open SourcePriceFamilySupport (Isolated firstRay removedRay)
open OneFamilyPaperRequestBounds (decodeChunk)
open private digit unpack readRows from Collatz.Community.Ledger.TriplingMersenneSupport

private def rowOK (r : RequestRay) : Bool :=
  let g := r.parentStride.gcd 429981696
  if r.parentBase % g = 171946 % g then decide (r = firstRay ∨ r = removedRay)
  else true

private def blockOK (c : ℕ × ℕ × String) : Bool := (decodeChunk c).all rowOK
private def checkAt (i : Nat) : Bool := blockOK (chunks[i]!)

/-- Read each ASCII block through the original Huffman decoder. -/
private theorem check_chars (i : Nat) (cs : List Char)
    (packed : (chunks[i]!).2.2 = String.ofList cs)
    (checked : (readRows (chunks[i]!).1 (chunks[i]!).2.1
      (cs.foldr (fun c n => digit c + 64*n) 0)).all rowOK = true) : checkAt i = true := by
  change (readRows (chunks[i]!).1 (chunks[i]!).2.1 (unpack (chunks[i]!).2.2)).all rowOK = true
  rw [packed, unpack, String.toList_ofList]
  exact checked

private theorem checked_000 : checkAt 0=true := check_chars 0 _ rfl (by decide +kernel)
private theorem checked_001 : checkAt 1=true := check_chars 1 _ rfl (by decide +kernel)
private theorem checked_002 : checkAt 2=true := check_chars 2 _ rfl (by decide +kernel)
private theorem checked_003 : checkAt 3=true := check_chars 3 _ rfl (by decide +kernel)
private theorem checked_004 : checkAt 4=true := check_chars 4 _ rfl (by decide +kernel)
private theorem checked_005 : checkAt 5=true := check_chars 5 _ rfl (by decide +kernel)
private theorem checked_006 : checkAt 6=true := check_chars 6 _ rfl (by decide +kernel)
private theorem checked_007 : checkAt 7=true := check_chars 7 _ rfl (by decide +kernel)
private theorem checked_008 : checkAt 8=true := check_chars 8 _ rfl (by decide +kernel)
private theorem checked_009 : checkAt 9=true := check_chars 9 _ rfl (by decide +kernel)
private theorem checked_010 : checkAt 10=true := check_chars 10 _ rfl (by decide +kernel)
private theorem checked_011 : checkAt 11=true := check_chars 11 _ rfl (by decide +kernel)
private theorem checked_012 : checkAt 12=true := check_chars 12 _ rfl (by decide +kernel)
private theorem checked_013 : checkAt 13=true := check_chars 13 _ rfl (by decide +kernel)
private theorem checked_014 : checkAt 14=true := check_chars 14 _ rfl (by decide +kernel)
private theorem checked_015 : checkAt 15=true := check_chars 15 _ rfl (by decide +kernel)
private theorem checked_016 : checkAt 16=true := check_chars 16 _ rfl (by decide +kernel)
private theorem checked_017 : checkAt 17=true := check_chars 17 _ rfl (by decide +kernel)
private theorem checked_018 : checkAt 18=true := check_chars 18 _ rfl (by decide +kernel)
private theorem checked_019 : checkAt 19=true := check_chars 19 _ rfl (by decide +kernel)
private theorem checked_020 : checkAt 20=true := check_chars 20 _ rfl (by decide +kernel)
private theorem checked_021 : checkAt 21=true := check_chars 21 _ rfl (by decide +kernel)
private theorem checked_022 : checkAt 22=true := check_chars 22 _ rfl (by decide +kernel)
private theorem checked_023 : checkAt 23=true := check_chars 23 _ rfl (by decide +kernel)
private theorem checked_024 : checkAt 24=true := check_chars 24 _ rfl (by decide +kernel)
private theorem checked_025 : checkAt 25=true := check_chars 25 _ rfl (by decide +kernel)
private theorem checked_026 : checkAt 26=true := check_chars 26 _ rfl (by decide +kernel)
private theorem checked_027 : checkAt 27=true := check_chars 27 _ rfl (by decide +kernel)
private theorem checked_028 : checkAt 28=true := check_chars 28 _ rfl (by decide +kernel)
private theorem checked_029 : checkAt 29=true := check_chars 29 _ rfl (by decide +kernel)
private theorem checked_030 : checkAt 30=true := check_chars 30 _ rfl (by decide +kernel)
private theorem checked_031 : checkAt 31=true := check_chars 31 _ rfl (by decide +kernel)
private theorem checked_032 : checkAt 32=true := check_chars 32 _ rfl (by decide +kernel)
private theorem checked_033 : checkAt 33=true := check_chars 33 _ rfl (by decide +kernel)
private theorem checked_034 : checkAt 34=true := check_chars 34 _ rfl (by decide +kernel)
private theorem checked_035 : checkAt 35=true := check_chars 35 _ rfl (by decide +kernel)
private theorem checked_036 : checkAt 36=true := check_chars 36 _ rfl (by decide +kernel)
private theorem checked_037 : checkAt 37=true := check_chars 37 _ rfl (by decide +kernel)
private theorem checked_038 : checkAt 38=true := check_chars 38 _ rfl (by decide +kernel)
private theorem checked_039 : checkAt 39=true := check_chars 39 _ rfl (by decide +kernel)
private theorem checked_040 : checkAt 40=true := check_chars 40 _ rfl (by decide +kernel)
private theorem checked_041 : checkAt 41=true := check_chars 41 _ rfl (by decide +kernel)
private theorem checked_042 : checkAt 42=true := check_chars 42 _ rfl (by decide +kernel)
private theorem checked_043 : checkAt 43=true := check_chars 43 _ rfl (by decide +kernel)
private theorem checked_044 : checkAt 44=true := check_chars 44 _ rfl (by decide +kernel)
private theorem checked_045 : checkAt 45=true := check_chars 45 _ rfl (by decide +kernel)
private theorem checked_046 : checkAt 46=true := check_chars 46 _ rfl (by decide +kernel)
private theorem checked_047 : checkAt 47=true := check_chars 47 _ rfl (by decide +kernel)
private theorem checked_048 : checkAt 48=true := check_chars 48 _ rfl (by decide +kernel)
private theorem checked_049 : checkAt 49=true := check_chars 49 _ rfl (by decide +kernel)
private theorem checked_050 : checkAt 50=true := check_chars 50 _ rfl (by decide +kernel)
private theorem checked_051 : checkAt 51=true := check_chars 51 _ rfl (by decide +kernel)
private theorem checked_052 : checkAt 52=true := check_chars 52 _ rfl (by decide +kernel)
private theorem checked_053 : checkAt 53=true := check_chars 53 _ rfl (by decide +kernel)
private theorem checked_054 : checkAt 54=true := check_chars 54 _ rfl (by decide +kernel)
private theorem checked_055 : checkAt 55=true := check_chars 55 _ rfl (by decide +kernel)
private theorem checked_056 : checkAt 56=true := check_chars 56 _ rfl (by decide +kernel)
private theorem checked_057 : checkAt 57=true := check_chars 57 _ rfl (by decide +kernel)
private theorem checked_058 : checkAt 58=true := check_chars 58 _ rfl (by decide +kernel)
private theorem checked_059 : checkAt 59=true := check_chars 59 _ rfl (by decide +kernel)
private theorem checked_060 : checkAt 60=true := check_chars 60 _ rfl (by decide +kernel)
private theorem checked_061 : checkAt 61=true := check_chars 61 _ rfl (by decide +kernel)
private theorem checked_062 : checkAt 62=true := check_chars 62 _ rfl (by decide +kernel)
private theorem checked_063 : checkAt 63=true := check_chars 63 _ rfl (by decide +kernel)
private theorem checked_064 : checkAt 64=true := check_chars 64 _ rfl (by decide +kernel)
private theorem checked_065 : checkAt 65=true := check_chars 65 _ rfl (by decide +kernel)
private theorem checked_066 : checkAt 66=true := check_chars 66 _ rfl (by decide +kernel)
private theorem checked_067 : checkAt 67=true := check_chars 67 _ rfl (by decide +kernel)
private theorem checked_068 : checkAt 68=true := check_chars 68 _ rfl (by decide +kernel)
private theorem checked_069 : checkAt 69=true := check_chars 69 _ rfl (by decide +kernel)
private theorem checked_070 : checkAt 70=true := check_chars 70 _ rfl (by decide +kernel)
private theorem checked_071 : checkAt 71=true := check_chars 71 _ rfl (by decide +kernel)
private theorem checked_072 : checkAt 72=true := check_chars 72 _ rfl (by decide +kernel)
private theorem checked_073 : checkAt 73=true := check_chars 73 _ rfl (by decide +kernel)
private theorem checked_074 : checkAt 74=true := check_chars 74 _ rfl (by decide +kernel)
private theorem checked_075 : checkAt 75=true := check_chars 75 _ rfl (by decide +kernel)
private theorem checked_076 : checkAt 76=true := check_chars 76 _ rfl (by decide +kernel)
private theorem checked_077 : checkAt 77=true := check_chars 77 _ rfl (by decide +kernel)
private theorem checked_078 : checkAt 78=true := check_chars 78 _ rfl (by decide +kernel)
private theorem checked_079 : checkAt 79=true := check_chars 79 _ rfl (by decide +kernel)
private theorem checked_080 : checkAt 80=true := check_chars 80 _ rfl (by decide +kernel)
private theorem checked_081 : checkAt 81=true := check_chars 81 _ rfl (by decide +kernel)
private theorem checked_082 : checkAt 82=true := check_chars 82 _ rfl (by decide +kernel)
private theorem checked_083 : checkAt 83=true := check_chars 83 _ rfl (by decide +kernel)
private theorem checked_084 : checkAt 84=true := check_chars 84 _ rfl (by decide +kernel)
private theorem checked_085 : checkAt 85=true := check_chars 85 _ rfl (by decide +kernel)
private theorem checked_086 : checkAt 86=true := check_chars 86 _ rfl (by decide +kernel)
private theorem checked_087 : checkAt 87=true := check_chars 87 _ rfl (by decide +kernel)
private theorem checked_088 : checkAt 88=true := check_chars 88 _ rfl (by decide +kernel)
private theorem checked_089 : checkAt 89=true := check_chars 89 _ rfl (by decide +kernel)
private theorem checked_090 : checkAt 90=true := check_chars 90 _ rfl (by decide +kernel)
private theorem checked_091 : checkAt 91=true := check_chars 91 _ rfl (by decide +kernel)
private theorem checked_092 : checkAt 92=true := check_chars 92 _ rfl (by decide +kernel)
private theorem checked_093 : checkAt 93=true := check_chars 93 _ rfl (by decide +kernel)
private theorem checked_094 : checkAt 94=true := check_chars 94 _ rfl (by decide +kernel)
private theorem checked_095 : checkAt 95=true := check_chars 95 _ rfl (by decide +kernel)
private theorem checked_096 : checkAt 96=true := check_chars 96 _ rfl (by decide +kernel)
private theorem checked_097 : checkAt 97=true := check_chars 97 _ rfl (by decide +kernel)
private theorem checked_098 : checkAt 98=true := check_chars 98 _ rfl (by decide +kernel)
private theorem checked_099 : checkAt 99=true := check_chars 99 _ rfl (by decide +kernel)
private theorem checked_100 : checkAt 100=true := check_chars 100 _ rfl (by decide +kernel)
private theorem checked_101 : checkAt 101=true := check_chars 101 _ rfl (by decide +kernel)
private theorem checked_102 : checkAt 102=true := check_chars 102 _ rfl (by decide +kernel)
private theorem checked_103 : checkAt 103=true := check_chars 103 _ rfl (by decide +kernel)
private theorem checked_104 : checkAt 104=true := check_chars 104 _ rfl (by decide +kernel)
private theorem checked_105 : checkAt 105=true := check_chars 105 _ rfl (by decide +kernel)
private theorem checked_106 : checkAt 106=true := check_chars 106 _ rfl (by decide +kernel)
private theorem checked_107 : checkAt 107=true := check_chars 107 _ rfl (by decide +kernel)
private theorem checked_108 : checkAt 108=true := check_chars 108 _ rfl (by decide +kernel)
private theorem checked_109 : checkAt 109=true := check_chars 109 _ rfl (by decide +kernel)
private theorem checked_110 : checkAt 110=true := check_chars 110 _ rfl (by decide +kernel)
private theorem checked_111 : checkAt 111=true := check_chars 111 _ rfl (by decide +kernel)
private theorem checked_112 : checkAt 112=true := check_chars 112 _ rfl (by decide +kernel)
private theorem checked_113 : checkAt 113=true := check_chars 113 _ rfl (by decide +kernel)
private theorem checked_114 : checkAt 114=true := check_chars 114 _ rfl (by decide +kernel)
private theorem checked_115 : checkAt 115=true := check_chars 115 _ rfl (by decide +kernel)
private theorem checked_116 : checkAt 116=true := check_chars 116 _ rfl (by decide +kernel)
private theorem checked_117 : checkAt 117=true := check_chars 117 _ rfl (by decide +kernel)
private theorem checked_118 : checkAt 118=true := check_chars 118 _ rfl (by decide +kernel)
private theorem checked_119 : checkAt 119=true := check_chars 119 _ rfl (by decide +kernel)
private theorem checked_120 : checkAt 120=true := check_chars 120 _ rfl (by decide +kernel)
private theorem checked_121 : checkAt 121=true := check_chars 121 _ rfl (by decide +kernel)
private theorem checked_122 : checkAt 122=true := check_chars 122 _ rfl (by decide +kernel)
private theorem checked_123 : checkAt 123=true := check_chars 123 _ rfl (by decide +kernel)
private theorem checked_124 : checkAt 124=true := check_chars 124 _ rfl (by decide +kernel)
private theorem checked_125 : checkAt 125=true := check_chars 125 _ rfl (by decide +kernel)
private theorem checked_126 : checkAt 126=true := check_chars 126 _ rfl (by decide +kernel)
private theorem checked_127 : checkAt 127=true := check_chars 127 _ rfl (by decide +kernel)
private theorem checked_128 : checkAt 128=true := check_chars 128 _ rfl (by decide +kernel)
private theorem checked_129 : checkAt 129=true := check_chars 129 _ rfl (by decide +kernel)
private theorem checked_130 : checkAt 130=true := check_chars 130 _ rfl (by decide +kernel)
private theorem checked_131 : checkAt 131=true := check_chars 131 _ rfl (by decide +kernel)
private theorem checked_132 : checkAt 132=true := check_chars 132 _ rfl (by decide +kernel)
private theorem checked_133 : checkAt 133=true := check_chars 133 _ rfl (by decide +kernel)
private theorem checked_134 : checkAt 134=true := check_chars 134 _ rfl (by decide +kernel)
private theorem checked_135 : checkAt 135=true := check_chars 135 _ rfl (by decide +kernel)
private theorem checked_136 : checkAt 136=true := check_chars 136 _ rfl (by decide +kernel)
private theorem checked_137 : checkAt 137=true := check_chars 137 _ rfl (by decide +kernel)
private theorem checked_138 : checkAt 138=true := check_chars 138 _ rfl (by decide +kernel)
private theorem checked_139 : checkAt 139=true := check_chars 139 _ rfl (by decide +kernel)
private theorem checked_140 : checkAt 140=true := check_chars 140 _ rfl (by decide +kernel)
private theorem checked_141 : checkAt 141=true := check_chars 141 _ rfl (by decide +kernel)
private theorem checked_142 : checkAt 142=true := check_chars 142 _ rfl (by decide +kernel)
private theorem checked_143 : checkAt 143=true := check_chars 143 _ rfl (by decide +kernel)
private theorem checked_144 : checkAt 144=true := check_chars 144 _ rfl (by decide +kernel)
private theorem checked_145 : checkAt 145=true := check_chars 145 _ rfl (by decide +kernel)
private theorem checked_146 : checkAt 146=true := check_chars 146 _ rfl (by decide +kernel)
private theorem checked_147 : checkAt 147=true := check_chars 147 _ rfl (by decide +kernel)
private theorem checked_148 : checkAt 148=true := check_chars 148 _ rfl (by decide +kernel)
private theorem checked_149 : checkAt 149=true := check_chars 149 _ rfl (by decide +kernel)
private theorem checked_150 : checkAt 150=true := check_chars 150 _ rfl (by decide +kernel)
private theorem checked_151 : checkAt 151=true := check_chars 151 _ rfl (by decide +kernel)
private theorem checked_152 : checkAt 152=true := check_chars 152 _ rfl (by decide +kernel)
private theorem checked_153 : checkAt 153=true := check_chars 153 _ rfl (by decide +kernel)
private theorem checked_154 : checkAt 154=true := check_chars 154 _ rfl (by decide +kernel)
private theorem checked_155 : checkAt 155=true := check_chars 155 _ rfl (by decide +kernel)
private theorem checked_156 : checkAt 156=true := check_chars 156 _ rfl (by decide +kernel)
private theorem checked_157 : checkAt 157=true := check_chars 157 _ rfl (by decide +kernel)
private theorem checked_158 : checkAt 158=true := check_chars 158 _ rfl (by decide +kernel)
private theorem checked_159 : checkAt 159=true := check_chars 159 _ rfl (by decide +kernel)
private theorem checked_160 : checkAt 160=true := check_chars 160 _ rfl (by decide +kernel)
private theorem checked_161 : checkAt 161=true := check_chars 161 _ rfl (by decide +kernel)
private theorem checked_162 : checkAt 162=true := check_chars 162 _ rfl (by decide +kernel)
private theorem checked_163 : checkAt 163=true := check_chars 163 _ rfl (by decide +kernel)
private theorem checked_164 : checkAt 164=true := check_chars 164 _ rfl (by decide +kernel)
private theorem checked_165 : checkAt 165=true := check_chars 165 _ rfl (by decide +kernel)
private theorem checked_166 : checkAt 166=true := check_chars 166 _ rfl (by decide +kernel)
private theorem checked_167 : checkAt 167=true := check_chars 167 _ rfl (by decide +kernel)
private theorem checked_168 : checkAt 168=true := check_chars 168 _ rfl (by decide +kernel)
private theorem checked_169 : checkAt 169=true := check_chars 169 _ rfl (by decide +kernel)
private theorem checked_170 : checkAt 170=true := check_chars 170 _ rfl (by decide +kernel)
private theorem checked_171 : checkAt 171=true := check_chars 171 _ rfl (by decide +kernel)
private theorem checked_172 : checkAt 172=true := check_chars 172 _ rfl (by decide +kernel)
private theorem checked_173 : checkAt 173=true := check_chars 173 _ rfl (by decide +kernel)
private theorem checked_174 : checkAt 174=true := check_chars 174 _ rfl (by decide +kernel)
private theorem checked_175 : checkAt 175=true := check_chars 175 _ rfl (by decide +kernel)
private theorem checked_176 : checkAt 176=true := check_chars 176 _ rfl (by decide +kernel)
private theorem checked_177 : checkAt 177=true := check_chars 177 _ rfl (by decide +kernel)
private theorem checked_178 : checkAt 178=true := check_chars 178 _ rfl (by decide +kernel)
private theorem checked_179 : checkAt 179=true := check_chars 179 _ rfl (by decide +kernel)
private theorem checked_180 : checkAt 180=true := check_chars 180 _ rfl (by decide +kernel)
private theorem checked_181 : checkAt 181=true := check_chars 181 _ rfl (by decide +kernel)
private theorem checked_182 : checkAt 182=true := check_chars 182 _ rfl (by decide +kernel)
private theorem checked_183 : checkAt 183=true := check_chars 183 _ rfl (by decide +kernel)
private theorem checked_184 : checkAt 184=true := check_chars 184 _ rfl (by decide +kernel)
private theorem checked_185 : checkAt 185=true := check_chars 185 _ rfl (by decide +kernel)
private theorem checked_186 : checkAt 186=true := check_chars 186 _ rfl (by decide +kernel)
private theorem checked_187 : checkAt 187=true := check_chars 187 _ rfl (by decide +kernel)
private theorem checked_188 : checkAt 188=true := check_chars 188 _ rfl (by decide +kernel)
private theorem checked_189 : checkAt 189=true := check_chars 189 _ rfl (by decide +kernel)
private theorem checked_190 : checkAt 190=true := check_chars 190 _ rfl (by decide +kernel)
private theorem checked_191 : checkAt 191=true := check_chars 191 _ rfl (by decide +kernel)
private theorem checked_192 : checkAt 192=true := check_chars 192 _ rfl (by decide +kernel)
private theorem checked_193 : checkAt 193=true := check_chars 193 _ rfl (by decide +kernel)
private theorem checked_194 : checkAt 194=true := check_chars 194 _ rfl (by decide +kernel)
private theorem checked_195 : checkAt 195=true := check_chars 195 _ rfl (by decide +kernel)
private theorem checked_196 : checkAt 196=true := check_chars 196 _ rfl (by decide +kernel)
private theorem checked_197 : checkAt 197=true := check_chars 197 _ rfl (by decide +kernel)
private theorem checked_198 : checkAt 198=true := check_chars 198 _ rfl (by decide +kernel)
private theorem checked_199 : checkAt 199=true := check_chars 199 _ rfl (by decide +kernel)
private theorem checked_200 : checkAt 200=true := check_chars 200 _ rfl (by decide +kernel)
private theorem checked_201 : checkAt 201=true := check_chars 201 _ rfl (by decide +kernel)
private theorem checked_202 : checkAt 202=true := check_chars 202 _ rfl (by decide +kernel)
private theorem checked_203 : checkAt 203=true := check_chars 203 _ rfl (by decide +kernel)
private theorem checked_204 : checkAt 204=true := check_chars 204 _ rfl (by decide +kernel)
private theorem checked_205 : checkAt 205=true := check_chars 205 _ rfl (by decide +kernel)
private theorem checked_206 : checkAt 206=true := check_chars 206 _ rfl (by decide +kernel)
private theorem checked_207 : checkAt 207=true := check_chars 207 _ rfl (by decide +kernel)
private theorem checked_208 : checkAt 208=true := check_chars 208 _ rfl (by decide +kernel)
private theorem checked_209 : checkAt 209=true := check_chars 209 _ rfl (by decide +kernel)
private theorem checked_210 : checkAt 210=true := check_chars 210 _ rfl (by decide +kernel)
private theorem checked_211 : checkAt 211=true := check_chars 211 _ rfl (by decide +kernel)
private theorem checked_212 : checkAt 212=true := check_chars 212 _ rfl (by decide +kernel)
private theorem checked_213 : checkAt 213=true := check_chars 213 _ rfl (by decide +kernel)
private theorem checked_214 : checkAt 214=true := check_chars 214 _ rfl (by decide +kernel)
private theorem checked_215 : checkAt 215=true := check_chars 215 _ rfl (by decide +kernel)
private theorem checked_216 : checkAt 216=true := check_chars 216 _ rfl (by decide +kernel)
private theorem checked_217 : checkAt 217=true := check_chars 217 _ rfl (by decide +kernel)
private theorem checked_218 : checkAt 218=true := check_chars 218 _ rfl (by decide +kernel)
private theorem checked_219 : checkAt 219=true := check_chars 219 _ rfl (by decide +kernel)
private theorem checked_220 : checkAt 220=true := check_chars 220 _ rfl (by decide +kernel)
private theorem checked_221 : checkAt 221=true := check_chars 221 _ rfl (by decide +kernel)
private theorem checked_222 : checkAt 222=true := check_chars 222 _ rfl (by decide +kernel)
private theorem checked_223 : checkAt 223=true := check_chars 223 _ rfl (by decide +kernel)
private theorem checked_224 : checkAt 224=true := check_chars 224 _ rfl (by decide +kernel)
private theorem checked_225 : checkAt 225=true := check_chars 225 _ rfl (by decide +kernel)
private theorem checked_226 : checkAt 226=true := check_chars 226 _ rfl (by decide +kernel)
private theorem checked_227 : checkAt 227=true := check_chars 227 _ rfl (by decide +kernel)
private theorem checked_228 : checkAt 228=true := check_chars 228 _ rfl (by decide +kernel)
private theorem checked_229 : checkAt 229=true := check_chars 229 _ rfl (by decide +kernel)
private theorem checked_230 : checkAt 230=true := check_chars 230 _ rfl (by decide +kernel)
private theorem checked_231 : checkAt 231=true := check_chars 231 _ rfl (by decide +kernel)
private theorem checked_232 : checkAt 232=true := check_chars 232 _ rfl (by decide +kernel)
private theorem checked_233 : checkAt 233=true := check_chars 233 _ rfl (by decide +kernel)
private theorem checked_234 : checkAt 234=true := check_chars 234 _ rfl (by decide +kernel)
private theorem checked_235 : checkAt 235=true := check_chars 235 _ rfl (by decide +kernel)
private theorem checked_236 : checkAt 236=true := check_chars 236 _ rfl (by decide +kernel)
private theorem checked_237 : checkAt 237=true := check_chars 237 _ rfl (by decide +kernel)
private theorem checked_238 : checkAt 238=true := check_chars 238 _ rfl (by decide +kernel)
private theorem checked_239 : checkAt 239=true := check_chars 239 _ rfl (by decide +kernel)
private theorem checked_240 : checkAt 240=true := check_chars 240 _ rfl (by decide +kernel)
private theorem checked_241 : checkAt 241=true := check_chars 241 _ rfl (by decide +kernel)
private theorem checked_242 : checkAt 242=true := check_chars 242 _ rfl (by decide +kernel)
private theorem checked_243 : checkAt 243=true := check_chars 243 _ rfl (by decide +kernel)
private theorem checked_244 : checkAt 244=true := check_chars 244 _ rfl (by decide +kernel)
private theorem checked_245 : checkAt 245=true := check_chars 245 _ rfl (by decide +kernel)
private theorem checked_246 : checkAt 246=true := check_chars 246 _ rfl (by decide +kernel)
private theorem checked_247 : checkAt 247=true := check_chars 247 _ rfl (by decide +kernel)
private theorem checked_248 : checkAt 248=true := check_chars 248 _ rfl (by decide +kernel)
private theorem checked_249 : checkAt 249=true := check_chars 249 _ rfl (by decide +kernel)
private theorem checked_250 : checkAt 250=true := check_chars 250 _ rfl (by decide +kernel)
private theorem checked_251 : checkAt 251=true := check_chars 251 _ rfl (by decide +kernel)
private theorem checked_252 : checkAt 252=true := check_chars 252 _ rfl (by decide +kernel)
private theorem checked_253 : checkAt 253=true := check_chars 253 _ rfl (by decide +kernel)
private theorem checked_254 : checkAt 254=true := check_chars 254 _ rfl (by decide +kernel)
private theorem checked_255 : checkAt 255=true := check_chars 255 _ rfl (by decide +kernel)
private theorem checked_256 : checkAt 256=true := check_chars 256 _ rfl (by decide +kernel)
private theorem checked_257 : checkAt 257=true := check_chars 257 _ rfl (by decide +kernel)
private theorem checked_258 : checkAt 258=true := check_chars 258 _ rfl (by decide +kernel)
private theorem checked_259 : checkAt 259=true := check_chars 259 _ rfl (by decide +kernel)
private theorem checked_260 : checkAt 260=true := check_chars 260 _ rfl (by decide +kernel)
private theorem checked_261 : checkAt 261=true := check_chars 261 _ rfl (by decide +kernel)
private theorem checked_262 : checkAt 262=true := check_chars 262 _ rfl (by decide +kernel)
private theorem checked_263 : checkAt 263=true := check_chars 263 _ rfl (by decide +kernel)
private theorem checked_264 : checkAt 264=true := check_chars 264 _ rfl (by decide +kernel)
private theorem checked_265 : checkAt 265=true := check_chars 265 _ rfl (by decide +kernel)
private theorem checked_266 : checkAt 266=true := check_chars 266 _ rfl (by decide +kernel)
private theorem checked_267 : checkAt 267=true := check_chars 267 _ rfl (by decide +kernel)
private theorem checked_268 : checkAt 268=true := check_chars 268 _ rfl (by decide +kernel)
private theorem checked_269 : checkAt 269=true := check_chars 269 _ rfl (by decide +kernel)
private theorem checked_270 : checkAt 270=true := check_chars 270 _ rfl (by decide +kernel)
private theorem checked_271 : checkAt 271=true := check_chars 271 _ rfl (by decide +kernel)
private theorem checked_272 : checkAt 272=true := check_chars 272 _ rfl (by decide +kernel)
private theorem checked_273 : checkAt 273=true := check_chars 273 _ rfl (by decide +kernel)
private theorem checked_274 : checkAt 274=true := check_chars 274 _ rfl (by decide +kernel)
private theorem checked_275 : checkAt 275=true := check_chars 275 _ rfl (by decide +kernel)
private theorem checked_276 : checkAt 276=true := check_chars 276 _ rfl (by decide +kernel)
private theorem checked_277 : checkAt 277=true := check_chars 277 _ rfl (by decide +kernel)
private theorem checked_278 : checkAt 278=true := check_chars 278 _ rfl (by decide +kernel)
private theorem checked_279 : checkAt 279=true := check_chars 279 _ rfl (by decide +kernel)
private theorem checked_280 : checkAt 280=true := check_chars 280 _ rfl (by decide +kernel)
private theorem checked_281 : checkAt 281=true := check_chars 281 _ rfl (by decide +kernel)
private theorem checked_282 : checkAt 282=true := check_chars 282 _ rfl (by decide +kernel)
private theorem checked_283 : checkAt 283=true := check_chars 283 _ rfl (by decide +kernel)
private theorem checked_284 : checkAt 284=true := check_chars 284 _ rfl (by decide +kernel)
private theorem checked_285 : checkAt 285=true := check_chars 285 _ rfl (by decide +kernel)
private theorem checked_286 : checkAt 286=true := check_chars 286 _ rfl (by decide +kernel)
private theorem checked_287 : checkAt 287=true := check_chars 287 _ rfl (by decide +kernel)
private theorem checked_288 : checkAt 288=true := check_chars 288 _ rfl (by decide +kernel)
private theorem checked_289 : checkAt 289=true := check_chars 289 _ rfl (by decide +kernel)
private theorem checked_290 : checkAt 290=true := check_chars 290 _ rfl (by decide +kernel)
private theorem checked_291 : checkAt 291=true := check_chars 291 _ rfl (by decide +kernel)
private theorem checked_292 : checkAt 292=true := check_chars 292 _ rfl (by decide +kernel)
private theorem checked_293 : checkAt 293=true := check_chars 293 _ rfl (by decide +kernel)
private theorem checked_294 : checkAt 294=true := check_chars 294 _ rfl (by decide +kernel)

private def rangeFacts (f : Nat → Bool) (base : Nat) : Nat → Prop
  | 0 => True
  | n + 1 => f (base+n) = true ∧ rangeFacts f base n

private theorem range_at (f : Nat → Bool) (base : Nat) {n : Nat}
    (h : rangeFacts f base n) (i : Nat) (hi : i<n) : f (base+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lt : i<n
    · exact ih h.2 lt
    · have e : i=n := by omega
      subst i
      exact h.1

private theorem all_chunks_facts : rangeFacts checkAt 0 295 :=
  ⟨checked_294,
  ⟨checked_293,
  ⟨checked_292,
  ⟨checked_291,
  ⟨checked_290,
  ⟨checked_289,
  ⟨checked_288,
  ⟨checked_287,
  ⟨checked_286,
  ⟨checked_285,
  ⟨checked_284,
  ⟨checked_283,
  ⟨checked_282,
  ⟨checked_281,
  ⟨checked_280,
  ⟨checked_279,
  ⟨checked_278,
  ⟨checked_277,
  ⟨checked_276,
  ⟨checked_275,
  ⟨checked_274,
  ⟨checked_273,
  ⟨checked_272,
  ⟨checked_271,
  ⟨checked_270,
  ⟨checked_269,
  ⟨checked_268,
  ⟨checked_267,
  ⟨checked_266,
  ⟨checked_265,
  ⟨checked_264,
  ⟨checked_263,
  ⟨checked_262,
  ⟨checked_261,
  ⟨checked_260,
  ⟨checked_259,
  ⟨checked_258,
  ⟨checked_257,
  ⟨checked_256,
  ⟨checked_255,
  ⟨checked_254,
  ⟨checked_253,
  ⟨checked_252,
  ⟨checked_251,
  ⟨checked_250,
  ⟨checked_249,
  ⟨checked_248,
  ⟨checked_247,
  ⟨checked_246,
  ⟨checked_245,
  ⟨checked_244,
  ⟨checked_243,
  ⟨checked_242,
  ⟨checked_241,
  ⟨checked_240,
  ⟨checked_239,
  ⟨checked_238,
  ⟨checked_237,
  ⟨checked_236,
  ⟨checked_235,
  ⟨checked_234,
  ⟨checked_233,
  ⟨checked_232,
  ⟨checked_231,
  ⟨checked_230,
  ⟨checked_229,
  ⟨checked_228,
  ⟨checked_227,
  ⟨checked_226,
  ⟨checked_225,
  ⟨checked_224,
  ⟨checked_223,
  ⟨checked_222,
  ⟨checked_221,
  ⟨checked_220,
  ⟨checked_219,
  ⟨checked_218,
  ⟨checked_217,
  ⟨checked_216,
  ⟨checked_215,
  ⟨checked_214,
  ⟨checked_213,
  ⟨checked_212,
  ⟨checked_211,
  ⟨checked_210,
  ⟨checked_209,
  ⟨checked_208,
  ⟨checked_207,
  ⟨checked_206,
  ⟨checked_205,
  ⟨checked_204,
  ⟨checked_203,
  ⟨checked_202,
  ⟨checked_201,
  ⟨checked_200,
  ⟨checked_199,
  ⟨checked_198,
  ⟨checked_197,
  ⟨checked_196,
  ⟨checked_195,
  ⟨checked_194,
  ⟨checked_193,
  ⟨checked_192,
  ⟨checked_191,
  ⟨checked_190,
  ⟨checked_189,
  ⟨checked_188,
  ⟨checked_187,
  ⟨checked_186,
  ⟨checked_185,
  ⟨checked_184,
  ⟨checked_183,
  ⟨checked_182,
  ⟨checked_181,
  ⟨checked_180,
  ⟨checked_179,
  ⟨checked_178,
  ⟨checked_177,
  ⟨checked_176,
  ⟨checked_175,
  ⟨checked_174,
  ⟨checked_173,
  ⟨checked_172,
  ⟨checked_171,
  ⟨checked_170,
  ⟨checked_169,
  ⟨checked_168,
  ⟨checked_167,
  ⟨checked_166,
  ⟨checked_165,
  ⟨checked_164,
  ⟨checked_163,
  ⟨checked_162,
  ⟨checked_161,
  ⟨checked_160,
  ⟨checked_159,
  ⟨checked_158,
  ⟨checked_157,
  ⟨checked_156,
  ⟨checked_155,
  ⟨checked_154,
  ⟨checked_153,
  ⟨checked_152,
  ⟨checked_151,
  ⟨checked_150,
  ⟨checked_149,
  ⟨checked_148,
  ⟨checked_147,
  ⟨checked_146,
  ⟨checked_145,
  ⟨checked_144,
  ⟨checked_143,
  ⟨checked_142,
  ⟨checked_141,
  ⟨checked_140,
  ⟨checked_139,
  ⟨checked_138,
  ⟨checked_137,
  ⟨checked_136,
  ⟨checked_135,
  ⟨checked_134,
  ⟨checked_133,
  ⟨checked_132,
  ⟨checked_131,
  ⟨checked_130,
  ⟨checked_129,
  ⟨checked_128,
  ⟨checked_127,
  ⟨checked_126,
  ⟨checked_125,
  ⟨checked_124,
  ⟨checked_123,
  ⟨checked_122,
  ⟨checked_121,
  ⟨checked_120,
  ⟨checked_119,
  ⟨checked_118,
  ⟨checked_117,
  ⟨checked_116,
  ⟨checked_115,
  ⟨checked_114,
  ⟨checked_113,
  ⟨checked_112,
  ⟨checked_111,
  ⟨checked_110,
  ⟨checked_109,
  ⟨checked_108,
  ⟨checked_107,
  ⟨checked_106,
  ⟨checked_105,
  ⟨checked_104,
  ⟨checked_103,
  ⟨checked_102,
  ⟨checked_101,
  ⟨checked_100,
  ⟨checked_099,
  ⟨checked_098,
  ⟨checked_097,
  ⟨checked_096,
  ⟨checked_095,
  ⟨checked_094,
  ⟨checked_093,
  ⟨checked_092,
  ⟨checked_091,
  ⟨checked_090,
  ⟨checked_089,
  ⟨checked_088,
  ⟨checked_087,
  ⟨checked_086,
  ⟨checked_085,
  ⟨checked_084,
  ⟨checked_083,
  ⟨checked_082,
  ⟨checked_081,
  ⟨checked_080,
  ⟨checked_079,
  ⟨checked_078,
  ⟨checked_077,
  ⟨checked_076,
  ⟨checked_075,
  ⟨checked_074,
  ⟨checked_073,
  ⟨checked_072,
  ⟨checked_071,
  ⟨checked_070,
  ⟨checked_069,
  ⟨checked_068,
  ⟨checked_067,
  ⟨checked_066,
  ⟨checked_065,
  ⟨checked_064,
  ⟨checked_063,
  ⟨checked_062,
  ⟨checked_061,
  ⟨checked_060,
  ⟨checked_059,
  ⟨checked_058,
  ⟨checked_057,
  ⟨checked_056,
  ⟨checked_055,
  ⟨checked_054,
  ⟨checked_053,
  ⟨checked_052,
  ⟨checked_051,
  ⟨checked_050,
  ⟨checked_049,
  ⟨checked_048,
  ⟨checked_047,
  ⟨checked_046,
  ⟨checked_045,
  ⟨checked_044,
  ⟨checked_043,
  ⟨checked_042,
  ⟨checked_041,
  ⟨checked_040,
  ⟨checked_039,
  ⟨checked_038,
  ⟨checked_037,
  ⟨checked_036,
  ⟨checked_035,
  ⟨checked_034,
  ⟨checked_033,
  ⟨checked_032,
  ⟨checked_031,
  ⟨checked_030,
  ⟨checked_029,
  ⟨checked_028,
  ⟨checked_027,
  ⟨checked_026,
  ⟨checked_025,
  ⟨checked_024,
  ⟨checked_023,
  ⟨checked_022,
  ⟨checked_021,
  ⟨checked_020,
  ⟨checked_019,
  ⟨checked_018,
  ⟨checked_017,
  ⟨checked_016,
  ⟨checked_015,
  ⟨checked_014,
  ⟨checked_013,
  ⟨checked_012,
  ⟨checked_011,
  ⟨checked_010,
  ⟨checked_009,
  ⟨checked_008,
  ⟨checked_007,
  ⟨checked_006,
  ⟨checked_005,
  ⟨checked_004,
  ⟨checked_003,
  ⟨checked_002,
  ⟨checked_001,
  ⟨checked_000,
  True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem all_chunks (i : Fin 295) : checkAt (i.val) = true :=
  by simpa only [Nat.zero_add] using range_at checkAt 0 all_chunks_facts i.val i.isLt

private theorem chunk_count : chunks.length=295 := by decide +kernel

private theorem paper_checked : paperRequests.all rowOK = true := by
  have hc : chunks.all blockOK = true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have small : i<295 := by simpa only [chunk_count] using hi
    have checked := all_chunks ⟨i,small⟩
    change blockOK (chunks[i]!) = true at checked
    rwa [getElem!_pos chunks i hi,eq] at checked
  change (initialRequests ++ chunks.flatMap decodeChunk).all rowOK = true
  rw [List.all_append,List.all_flatMap]
  change (initialRequests.all rowOK && chunks.all blockOK) = true
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel,hc⟩

/-- The two possible intersecting requests are the known first ray and deleted ray. -/
theorem progression_isolated : Isolated := by
  intro r mem phase
  have ok := (List.all_eq_true.mp paper_checked) r mem
  simpa only [rowOK, ite_eq_left phase, decide_eq_true_eq] using ok


open TriplingMersenneSupport TriplingOrbitComponentResidual
open TriplingSingleGraphResidual SourcePriceOriginalRankGap

/-- The explicitly joined part of the omitted support. -/
def SecondLift (B : ℕ) : Prop :=
  ∃ h z : ℕ, 97 ≤ h ∧ 2^h=1+10460353203*z ∧ B=parentAt (4183019*z)

/-- The omitted domain after accounting for the second lift. -/
def OmittedRest (B : ℕ) : Prop := ¬ SourcePriceReduction.Support B ∧ ¬ SecondLift B

theorem join_replay_of_lift {B : ℕ} (lift : SecondLift B) : Join B (replayCap B) := by
  obtain ⟨h,z,high,cong,rfl⟩ := lift
  exact join_replay h z high cong

/-- At the original rank, only omitted parents outside the second lift
need independent join certificates. The height of those remaining
certificates is unrestricted. -/
theorem recover_iff_omitted_rest :
    RecoverRetainedRank ↔ ∀ B, 0 < B → S B → OmittedRest B → ∃ M, Join B M := by
  rw [recover_iff_label_sufficient, label_sufficient_iff]
  constructor
  · intro pay B pos sparse rest
    exact pay B pos sparse rest.1
  · intro pay B pos sparse omitted
    by_cases lift : SecondLift B
    · exact ⟨replayCap B, join_replay_of_lift lift⟩
    · exact pay B pos sparse ⟨omitted,lift⟩

/-- Omitted parents with valid original-wallet joins occur above every bound. -/
theorem cofinal_omitted_joins (N : ℕ) :
    ∃ B, N < B ∧ S B ∧ ¬ SourcePriceReduction.Support B ∧ SecondLift B ∧ Join B (replayCap B) := by
  obtain ⟨h,z,high,large,cong⟩ := cofinal_parameters N 97
  exact ⟨_,large,SourcePriceFamilySupport.old_of_survival _ (source_survives h z (by omega) cong),
    SourcePriceFamilySupport.absent_of_isolation progression_isolated _,
    ⟨h,z,high,cong,rfl⟩,join_replay h z high cong⟩

#print axioms progression_isolated
#print axioms source_survives
#print axioms affordable_hits
#print axioms join_replay
#print axioms recover_iff_omitted_rest
#print axioms cofinal_omitted_joins
end CollatzConjecture.SourcePriceSecondLift
