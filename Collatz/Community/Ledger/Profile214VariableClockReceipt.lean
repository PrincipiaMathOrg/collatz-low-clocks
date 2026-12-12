import Collatz.Community.Ledger.Profile214ReceiptParameters
import Collatz.Community.Ledger.Profile214ReceiptClock

/-! Original sparse purchases whose first possible upper meeting has no uniform clock bound. -/
namespace CollatzConjecture.Profile214VariableClockReceipt

open Function
open Profile214ReceiptBlocks
open Profile214ReceiptSource (request block_paths size_prices row_sparse)
open Profile214ReceiptClock (upper_clocks_disjoint)
open OriginalSparsePairedWords (lower_of_prefix Block)
open TriplingPhysicalBitHorizonWords (offset)
open TriplingOneFamilySparseRequests (parent Q rank_at_sparse)
open TriplingMersenneSupport (S)
open Profile214GapThreeF6 (helper mass parent_mass helper_admission)
open Profile214GapThreeF6Fixed (fixed_meetings lower_prefix_above upper_prefix_above)
open F6Request (Phase PaysAt phase_mass_bounds)
open OneFamilyChainEndToEnd (V label_iterate)
open Profile214F6TernaryPurchases (helper_sparse_iff parent_sparse)

abbrev B (j : ℕ) := Profile214GapThreeF6.parent j
abbrev C (a : ℕ) := parent request a
abbrev upper (n : ℕ) := 9*n-1
abbrev above (j n : ℕ) : Prop := B j < 196609*n

private theorem parent_lt (j : ℕ) : B j < 2731*mass j := by
  dsimp [B,Profile214GapThreeF6.parent,mass]
  omega

private theorem helper_lower (j : ℕ) : 1024*mass j ≤ helper j := by
  dsimp [helper,mass]
  omega

private theorem helper_upper (j : ℕ) : 8192*mass j ≤ upper (helper j) := by
  dsimp [helper,mass,upper]
  omega

private theorem step_le_double (n : ℕ) : shortcutStep n ≤ 2*n := by
  by_cases parity : n%2=0
  · rw [TowerJumpIsCollatz.ss_even _ parity]
    omega
  · rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega

private theorem iterate_le_pow (i n : ℕ) : shortcutStep^[i] n ≤ 2^i*n := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (step_le_double _))

private theorem lower_suffix (j : ℕ) {i : ℕ} (hi : i ≤ 16) :
    above j (shortcutStep^[i] (helper j)) := by
  have half := (helper_lower j).trans (F6SignedReplay.iterate_half i (helper j))
  have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
  have large := half.trans (Nat.mul_le_mul_right _ p)
  have expense := parent_lt j
  norm_num at large
  omega

private theorem upper_suffix (j : ℕ) {i : ℕ} (hi : i ≤ 25) :
    above j (shortcutStep^[i] (upper (helper j))) := by
  have expense := parent_lt j
  by_cases early : i ≤ 19
  · have half := (helper_upper j).trans (F6SignedReplay.iterate_half i (upper (helper j)))
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) early
    have large := half.trans (Nat.mul_le_mul_right _ p)
    norm_num at large
    omega
  · have last : (25-i)+i=25 := by omega
    have upperBound := iterate_le_pow (25-i) (shortcutStep^[i] (upper (helper j)))
    rw [←iterate_add_apply,last,Profile214GapThreeF6Fixed.upper_helper_fixed j] at upperBound
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 25-i ≤ 5 by omega)
    have low := upperBound.trans (Nat.mul_le_mul_right _ p)
    have m : 0 < mass j := by dsimp [mass]; omega
    norm_num at low
    omega

private theorem new_prefixes {u v j a : ℕ} (balanceEnough : (64:ℚ) ≤ balance u v)
    (large : 22*mass j ≤ C a)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*C a+offset (words u v).lo) :
    (∀ i ≤ clocks u v+16, above j (shortcutStep^[i] (C a))) ∧
      (∀ i ≤ clocks u v+25, above j (shortcutStep^[i] (upper (C a)))) := by
  have p : 0 < C a := by dsimp [C,parent,request]; omega
  have routes := Block.routes (a := words u v) p (helper_admission j).1 (by rwa [lo_length,lo_odds])
  have paths := block_paths eqn
  have expense : (B j:ℚ) < 2731*(mass j:ℚ) := by exact_mod_cast parent_lt j
  have cost : (22:ℚ)*(mass j:ℚ) ≤ (C a:ℚ) := by exact_mod_cast large
  have upperCost : (176:ℚ)*(mass j:ℚ) ≤ (upper (C a):ℚ) := by
    exact_mod_cast (show 176*mass j ≤ upper (C a) by dsimp [upper]; omega)
  have m : (0:ℚ) < (mass j:ℚ) := by positivity
  constructor
  · intro i hi
    by_cases early : i ≤ clocks u v
    · have f := lower_of_prefix routes.1 (all_lower balanceEnough)
        (by simpa only [lo_length] using early)
      have c₁ : (2731:ℚ)<196609*sigma*22 := by decide +kernel
      have c₂ : (0:ℚ) ≤ 196609*sigma := by decide +kernel
      have bottom := mul_le_mul_of_nonneg_left cost c₂
      have final := mul_le_mul_of_nonneg_left f (show (0:ℚ) ≤ 196609 by decide)
      have start := mul_lt_mul_of_pos_right c₁ m
      change B j < 196609*shortcutStep^[i] (C a)
      exact_mod_cast (show (B j:ℚ) < (196609:ℚ)*(shortcutStep^[i] (C a):ℚ) by
        linarith only [expense,bottom,final,start])
    · have decomp : i=(i-clocks u v)+clocks u v := by omega
      conv in shortcutStep^[i] (C a) => rw [decomp,iterate_add_apply,paths.1]
      exact lower_suffix j (by omega)
  · intro i hi
    by_cases early : i ≤ clocks u v
    · have f := lower_of_prefix routes.2 (all_upper balanceEnough)
        (by simpa only [(words u v).hi_length,lo_length] using early)
      have c₁ : (2731:ℚ)<196609*upperFloor*176 := by decide +kernel
      have c₂ : (0:ℚ) ≤ 196609*upperFloor := by decide +kernel
      have bottom := mul_le_mul_of_nonneg_left upperCost c₂
      have final := mul_le_mul_of_nonneg_left f (show (0:ℚ) ≤ 196609 by decide)
      have start := mul_lt_mul_of_pos_right c₁ m
      change B j < 196609*shortcutStep^[i] (upper (C a))
      exact_mod_cast (show (B j:ℚ) < (196609:ℚ)*(shortcutStep^[i] (upper (C a)):ℚ) by
        dsimp only [upper] at *
        linarith only [expense,bottom,final,start])
    · have decomp : i=(i-clocks u v)+clocks u v := by omega
      conv in shortcutStep^[i] (upper (C a)) => rw [decomp,iterate_add_apply,paths.2]
      exact upper_suffix j (by omega)

private theorem excluded {j : ℕ} (mod27 : j%27=3) : ¬ PaysAt j := by
  have n3 : j%3=0 := by rw [←Nat.mod_mod_of_dvd j (by decide : (3:ℕ) ∣ 27),mod27]
  have n9 : j%9=3 := by rw [←Nat.mod_mod_of_dvd j (by decide : (9:ℕ) ∣ 27),mod27]
  intro hit
  rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit
  · omega
  · omega
  · omega
  · omega
  all_goals
    have bad := congrArg (· % 27) hit
    rw [Nat.mod_mod_of_dvd _ (by decide),mod27] at bad
    omega

/-- A two-arm receipt in the literal original wallet, with clock and cutoff data. -/
structure Receipt (u v j a : ℕ) : Prop where
  originalParent : S (B j)
  originalHelper : S (C a)
  fixedHelperExcluded : ¬ S (helper j)
  helperAbove : above j (C a)
  helperSmaller : C a < B j
  rankImproves : V (C a) < V (B j)
  lowerMeeting : shortcutStep^[clocks u v+16] (C a)=shortcutStep^[4] (B j)
  upperMeeting : shortcutStep^[clocks u v+25] (upper (C a))=shortcutStep^[13] (upper (B j))
  parentLower : ∀ i ≤ 4, above j (shortcutStep^[i] (B j))
  parentUpper : ∀ i ≤ 13, above j (shortcutStep^[i] (upper (B j)))
  helperLower : ∀ i ≤ clocks u v+16, above j (shortcutStep^[i] (C a))
  helperUpper : ∀ i ≤ clocks u v+25, above j (shortcutStep^[i] (upper (C a)))
  upperDisjoint : ∀ i ≤ oddSteps u v, ∀ k ≤ oddSteps u v,
    shortcutStep^[i] (upper (B j)) ≠ shortcutStep^[k] (upper (C a))

theorem Receipt.callback {u v j a : ℕ} (r : Receipt u v j a) {P : ℕ → Prop}
    (invariant : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (B j)) :
    Q P (B j) := by
  have p : 0 < C a := by dsimp [C,parent,request]; omega
  have profile : C a%9=1 := by dsimp [C,parent,request]; omega
  have transfer := below _ p profile r.rankImproves
  change P (C a) ↔ P (upper (C a)) at transfer
  have lower : P (B j) ↔ P (C a) := by
    rw [label_iterate invariant 4 (B j),label_iterate invariant (clocks u v+16) (C a),r.lowerMeeting]
  have upperEq : P (upper (C a)) ↔ P (upper (B j)) := by
    rw [label_iterate invariant (clocks u v+25) (upper (C a)),label_iterate invariant 13 (upper (B j)),r.upperMeeting]
  exact lower.trans (transfer.trans upperEq)

private theorem receipt_of_data {u v j h w a : ℕ} (phase : Phase j h w)
    (mod27 : j%27=3) (good : (64:ℚ) ≤ balance u v)
    (low : 22*mass j ≤ C a) (big : Profile214ReceiptClock.bound u v < mass j)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*C a+offset (words u v).lo) :
    Receipt u v j a := by
  have b := parent_sparse phase
  have c := row_sparse phase good eqn
  have pr : C a < 27*mass j := (size_prices good eqn).2.1
  have improved : C a < B j := by
    have p : 3*B j=8192*mass j-34 := parent_mass j
    have m : 0 < mass j := by dsimp [mass]; omega
    omega
  have rank : V (C a) < V (B j) := by
    have rankC : V (C a)=C a := rank_at_sparse c
    have rankB : V (B j)=B j := rank_at_sparse b
    rw [rankC,rankB]
    exact improved
  obtain ⟨lowerB,lowerOld,upperB,upperOld⟩ := fixed_meetings j
  have pair := block_paths eqn
  have bounds := new_prefixes good low eqn
  refine ⟨b,c,fun s => excluded mod27 ((helper_sparse_iff phase).mp s),bounds.1 0 (by omega),
    improved,rank,?_,?_,lower_prefix_above j,upper_prefix_above j,bounds.1,bounds.2,upper_clocks_disjoint big eqn⟩
  · rw [add_comm (clocks u v) 16,iterate_add_apply,pair.1,lowerOld,lowerB]
  · rw [add_comm (clocks u v) 25,iterate_add_apply,pair.2,upperOld,upperB]

/-- A height threshold independent of the individual index in each ternary class. -/
def heightBound (u v : ℕ) : ℕ :=
  Profile214ReceiptParameters.massBound u v+Profile214ReceiptClock.bound u v

/-- Every sufficiently high genuine phase in the specified residue class gives a receipt. -/
theorem receipt_of_class {u v j h w : ℕ} (phase : Phase j h w)
    (large : heightBound u (v+1) < h)
    (modular : j ≡ Profile214ReceiptParameters.classResidue u (v+1) [MOD 3^(oddSteps u (v+1)+11)])
    (enough : (64:ℚ) ≤ balance u (v+1)) (less : balance u (v+1) < 74) :
    j%27=3 ∧ ∃ a,
      2^(clocks u (v+1))*helper j=3^(oddSteps u (v+1))*C a+offset (words u (v+1)).lo ∧
      22*mass j ≤ C a ∧ C a < 27*mass j ∧ Receipt u (v+1) j a := by
  have massLarge := large.trans (Nat.lt_two_pow_self.trans_le (phase_mass_bounds phase).1)
  obtain ⟨index,a,low,eqn⟩ := Profile214ReceiptParameters.parameters_of_class less modular
    (by dsimp [heightBound] at massLarge; omega)
  refine ⟨index,a,eqn,low,(size_prices enough eqn).2.1,receipt_of_data phase index enough low ?_ eqn⟩
  dsimp [heightBound] at massLarge
  omega

/-- Every positive return count gives arbitrarily high receipts on one explicit ternary class. -/
theorem cofinal_receipts (v : ℕ) :
    ∃ u, (64:ℚ) ≤ balance u (v+1) ∧ balance u (v+1) < 74 ∧
      (∀ u' < u, balance u' (v+1) < 64) ∧
      ∀ H, ∃ j h w a, H < h ∧ Phase j h w ∧
        j ≡ Profile214ReceiptParameters.classResidue u (v+1) [MOD 3^(oddSteps u (v+1)+11)] ∧
        j%27=3 ∧ Receipt u (v+1) j a := by
  obtain ⟨u,high,low,least⟩ := exists_least_balance (v+1)
  refine ⟨u,high,low,least,fun H => ?_⟩
  obtain ⟨j,h,w,ht,phase,modular⟩ :=
    Profile214ReceiptParameters.cofinal_class u v (max H (heightBound u (v+1)))
  obtain ⟨index,a,_,_,_,r⟩ := receipt_of_class phase ((le_max_right _ _).trans_lt ht) modular high low
  exact ⟨j,h,w,a,(le_max_left _ _).trans_lt ht,phase,modular,index,r⟩

/-- For every requested clock and height bound, there is an original two-arm purchase
whose upper paths cannot meet within that clock bound. -/
theorem exists_receipt (L H : ℕ) :
    ∃ u v j h w a, H < h ∧ Phase j h w ∧ L < oddSteps u v ∧ 1 ≤ v ∧
      (64:ℚ) ≤ balance u v ∧ balance u v < 74 ∧
      (∀ u' < u, balance u' v < 64) ∧ Receipt u v j a := by
  obtain ⟨u,high,low,least,cofinal⟩ := cofinal_receipts L
  obtain ⟨j,h,w,a,ht,phase,_,_,r⟩ := cofinal H
  exact ⟨u,L+1,j,h,w,a,ht,phase,by dsimp [oddSteps]; omega,by omega,high,low,least,r⟩

#print axioms Receipt.callback
#print axioms receipt_of_class
#print axioms cofinal_receipts
#print axioms exists_receipt

end CollatzConjecture.Profile214VariableClockReceipt
