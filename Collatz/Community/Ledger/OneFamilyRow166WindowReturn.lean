import Collatz.Community.Ledger.OneFamilyOwnerKeepTwoStarts
import Collatz.Community.Ledger.OneFamilyOwnerReturns

/-! # The fixed row-166 owner window (part lean-c9af6f23f873)

Window `m = 195830983421 + 247669456896*q` (`247669456896 = 2^22*3^10`), every `q` including zero, with
the raw owner source `SparseOwnerReturns.source m = 16873249827666452986560479641834143 + 2^76*3^24*q`.

* `smaller_unit_and_drops`: the donor `w` is a positive ternary unit strictly below the source with
  `T w = T^76 (source m)`; both previous row-three starts (`rowThreeStart m`, and the second start with
  stride `2^111*9`) drop below themselves inside their own binary-size horizon, at clocks 75 and 111, so
  neither is `live` for any `q`.
* `source_label`: from ordinary shortcut invariance and the original-source smaller-positive-unit
  induction hypothesis, `P (source m) ↔ P 1`.
* `cofinal_retained`: cofinally many `q` (in particular `m = 8+9t`, `t ≡ 141 mod 512`, `m ≡ 53135 mod 3^10`,
  uncovered) where the source and the row-166 start are both `live`, hence `Keep (source m)` by
  `OneFamilyOwnerKeepTwoStarts.keep_iff_row166`.

**Common odd tail.** The source after 76 steps and the row-166 start after 84 steps both equal the same
affine form `U q = 17813091259206562254660947621110601 + 3^72 q`, and both orbits stay at or above their
starts up to those clocks (checked as an affine prefix by `decide +kernel`). When `U q + 1 = 3*2^h`, the
next `h` shortcut steps are all odd and increasing (`T^z (2^z v - 1) = 3^z v - 1`), which covers the rest
of both binary-size horizons. Such `q` exist cofinally because `2^h ≡ (U 0 + 1)/3 (mod 3^71)` has the
solution `h = 2892238225311130671080329314366638 + 2*3^70*k` (a binary-power certificate).

This is a window return only: it does not assert that every `q` is live, and makes no ForwardPaid,
density or global-closure claim. -/

namespace CollatzConjecture.OneFamilyRow166WindowReturn
open Function OneFamilyRetainedSource
set_option maxRecDepth 150000
set_option maxHeartbeats 8000000

/-! ## Affine shortcut runs -/

private theorem affine_run (k a s j : ℕ) (hd : 2^k ∣ s) :
    shortcutStep^[k] (a+s*j) = shortcutStep^[k] a + shortcutSlope k a*(s/2^k)*j := by
  obtain ⟨z,hz⟩ := hd
  have he : s/2^k=z := by rw [hz,Nat.mul_comm,Nat.mul_div_cancel]; exact Nat.two_pow_pos k
  rw [he,show a+s*j=a+2^k*(z*j) by rw [hz]; ring,shortcutIterate_add_pow]
  ring

private def Prefix (k a s : ℕ) : Prop :=
  ∀ i : Fin (k+1), 2^i.val ∣ s ∧ a ≤ shortcutStep^[i.val] a ∧ s ≤ shortcutSlope i.val a*(s/2^i.val)
private instance (k a s : ℕ) : Decidable (Prefix k a s) := by unfold Prefix; infer_instance

private theorem prefix_ge {k a s : ℕ} (good : Prefix k a s) (j i : ℕ) (hi : i≤k) :
    a+s*j ≤ shortcutStep^[i] (a+s*j) := by
  obtain ⟨div,base,slope⟩ := good ⟨i,by omega⟩
  rw [affine_run i a s j div]
  exact Nat.add_le_add base (Nat.mul_le_mul_right j slope)

private theorem odd_run (i v : ℕ) (pos : 0<v) :
    shortcutStep^[i] (2^i*v-1) = 3^i*v-1 := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Nat.pow_succ]
    have e : 2^i*2*v=2*(2^i*v) := by ring
    have pv : 0<2^i*v := Nat.mul_pos (by positivity) pos
    rw [e,show shortcutStep (2*(2^i*v)-1)=2^i*(3*v)-1 by
      unfold shortcutStep; rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
      have : 2^i*(3*v)=3*(2^i*v) := by ring
      omega, ih (3*v) (by omega)]
    rw [Nat.pow_succ]
    ring_nf

/-- An affine prefix followed by an all-odd tail of length `h` keeps `a+s*j` from dropping inside any
horizon of at most `h+k` steps. -/
private theorem live_prefix {k a s j h ub us : ℕ} (good : Prefix k a s)
    (base : shortcutStep^[k] a=ub) (slope : shortcutSlope k a*(s/2^k)=us)
    (shape : ub+us*j+1=3*2^h) (horizon : Nat.size (a+s*j) ≤ h+k) :
    ∀ i ≤ Nat.size (a+s*j), a+s*j ≤ shortcutStep^[i] (a+s*j) := by
  have at_k : shortcutStep^[k] (a+s*j) = ub+us*j := by
    rw [affine_run k a s j (good ⟨k,by omega⟩).1,base,slope]
  have low : a+s*j≤ub+us*j := at_k ▸ prefix_ge good j k le_rfl
  intro i hi
  by_cases early : i≤k
  · exact prefix_ge good j i early
  obtain ⟨z, rfl⟩ : ∃ z, i = z + k := ⟨i-k, by omega⟩
  have hz : z≤h := by omega
  have hp : 2^z*(3*2^(h-z))=3*2^h := by
    rw [mul_left_comm, ← pow_add, show z+(h-z)=h by omega]
  have positive : 0<3*2^(h-z) := by positivity
  have hu : ub+us*j=2^z*(3*2^(h-z))-1 := by rw [hp]; omega
  rw [Function.iterate_add_apply,at_k,hu,odd_run z _ positive]
  have ge := Nat.mul_le_mul_right (3*2^(h-z)) (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega

private theorem survives (n f x : ℕ) (bound : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    TriplingOneFamilySparseRequests.drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have h := bound 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at h
    simp [TriplingOneFamilySparseRequests.drops, Nat.not_lt.mpr h]
  | succ f ih =>
    have h := bound 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at h
    have tail := ih (shortcutStep x) (fun i hi => by
      have q := bound (i+1) (by omega)
      rwa [Function.iterate_succ_apply] at q)
    simp [TriplingOneFamilySparseRequests.drops, Nat.not_lt.mpr h, tail]

/-- A smaller positive iterate inside the fuel makes `drops` true. -/
private theorem drops_of_lt (n : ℕ) : ∀ f x i, i ≤ f → 0 < shortcutStep^[i] x →
    shortcutStep^[i] x < n → TriplingOneFamilySparseRequests.drops n f x = true
  | 0, x, i, hi, p, l => by
    obtain rfl : i = 0 := by omega
    simp only [Function.iterate_zero, id_eq] at p l
    simp [TriplingOneFamilySparseRequests.drops, p, l]
  | f+1, x, 0, _, p, l => by
    simp only [Function.iterate_zero, id_eq] at p l
    simp [TriplingOneFamilySparseRequests.drops, p, l]
  | f+1, x, i+1, hi, p, l => by
    rw [Function.iterate_succ_apply] at p l
    have tail := drops_of_lt n f (shortcutStep x) i (by omega) p l
    simp [TriplingOneFamilySparseRequests.drops, tail]

private theorem not_live_of {n i : ℕ} (hi : i < Nat.size n) (p : 0 < shortcutStep^[i] n)
    (l : shortcutStep^[i] n < n) : ¬ live n := by
  unfold live
  rw [drops_of_lt n (Nat.size n) n i hi.le p l]
  simp

/-! ## The window's affine identities -/

private theorem source_eq (q : ℕ) : SparseOwnerReturns.source (195830983421+247669456896*q) =
    16873249827666452986560479641834143+21339772429604545991185303565500416*q := by
  unfold SparseOwnerReturns.source; ring

private theorem row166_eq (q : ℕ) : OneFamilyOwnerKeepSource.row166Start (195830983421+247669456896*q) =
    17775933974825563640162480610327327+22481406345591620468079990587523072*q := by
  unfold OneFamilyOwnerKeepSource.row166Start; ring

private theorem source_run (q : ℕ) :
    shortcutStep^[76] (16873249827666452986560479641834143+21339772429604545991185303565500416*q) =
      17813091259206562254660947621110601+22528399544939174411840147874772641*q := by
  rw [affine_run 76 _ _ q (by decide +kernel),
    show shortcutStep^[76] 16873249827666452986560479641834143 =
      17813091259206562254660947621110601 by decide +kernel,
    show shortcutSlope 76 16873249827666452986560479641834143 *
      (21339772429604545991185303565500416/2^76) = 22528399544939174411840147874772641 by decide +kernel]

private theorem deadA (q : ℕ) :
    ¬ live (25309874741499679479840719462751215+32009658644406818986777955348250624*q) := by
  have run : shortcutStep^[75] (25309874741499679479840719462751215+32009658644406818986777955348250624*q) =
      17813091259206562254660947621110601+22528399544939174411840147874772641*q := by
    rw [affine_run 75 _ _ q (by decide +kernel),
      show shortcutStep^[75] 25309874741499679479840719462751215 =
        17813091259206562254660947621110601 by decide +kernel,
      show shortcutSlope 75 25309874741499679479840719462751215 *
        (32009658644406818986777955348250624/2^75) = 22528399544939174411840147874772641 by decide +kernel]
  apply not_live_of (i := 75)
  · apply Nat.lt_size.mpr
    exact le_trans (by norm_num) (Nat.le_add_right _ _)
  · rw [run]; omega
  · rw [run]; omega

private theorem deadB (q : ℕ) :
    ¬ live (18474852561391736419769097692421119+23365335863406724328387233481490432*q) := by
  have run : shortcutStep^[111] (18474852561391736419769097692421119+23365335863406724328387233481490432*q) =
      17813091259206562254660947621110601+22528399544939174411840147874772641*q := by
    rw [affine_run 111 _ _ q (by decide +kernel),
      show shortcutStep^[111] 18474852561391736419769097692421119 =
        17813091259206562254660947621110601 by decide +kernel,
      show shortcutSlope 111 18474852561391736419769097692421119 *
        (23365335863406724328387233481490432/2^111) = 22528399544939174411840147874772641 by decide +kernel]
  apply not_live_of (i := 111)
  · apply Nat.lt_size.mpr
    exact le_trans (by norm_num) (Nat.le_add_right _ _)
  · rw [run]; omega
  · rw [run]; omega

/-! ## Exported theorems -/

theorem smaller_unit_and_drops (q : ℕ) :
    let m := 195830983421+247669456896*q
    let w := 11875394172804374836440631747407067+15018933029959449607893431916515094*q
    0<w ∧ w<SparseOwnerReturns.source m ∧ w%3=1 ∧
    shortcutStep w=shortcutStep^[76] (SparseOwnerReturns.source m) ∧
    ¬OneFamilyRetainedSource.live (25309874741499679479840719462751215+32009658644406818986777955348250624*q) ∧
    ¬OneFamilyRetainedSource.live (18474852561391736419769097692421119+23365335863406724328387233481490432*q) := by
  dsimp only
  have wodd : (11875394172804374836440631747407067+15018933029959449607893431916515094*q) % 2 = 1 := by
    omega
  rw [source_eq, source_run, step_odd wodd]
  exact ⟨by omega, by omega, by omega, by omega, deadA q, deadB q⟩

theorem source_label {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (q : ℕ)
    (earlier : ∀ y : ℕ, 0<y → y<SparseOwnerReturns.source (195830983421+247669456896*q) →
      y%3≠0 → (P y ↔ P 1)) : P (SparseOwnerReturns.source (195830983421+247669456896*q)) ↔ P 1 := by
  have h := smaller_unit_and_drops q
  dsimp only at h
  obtain ⟨wpos, wlt, wunit, wstep, -, -⟩ := h
  have tr : ∀ k n, P n ↔ P (shortcutStep^[k] n) := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; rw [Function.iterate_succ_apply']; exact (ih n).trans (inv _)
  have hw := earlier _ wpos wlt (by omega)
  refine (tr 76 _).trans ?_
  rw [← wstep]
  exact (inv _).symm.trans hw

/-! ## Cofinal common odd tails -/

/-- Binary exponentiation of 2 with a modulus applied after every squaring. -/
private def binaryPower (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    let a := binaryPower m fuel (e/2)
    (a*a*(if e%2=0 then 1 else 2))%m

private theorem binaryPower_spec (m f e : ℕ) (bits : e<2^f) :
    binaryPower m f e ≡ 2^e [MOD m] := by
  induction f generalizing e with
  | zero =>
    have hz : e=0 := by simpa using bits
    subst e
    simp [binaryPower,Nat.ModEq]
  | succ f ih =>
    have less : e/2<2^f := by rw [pow_succ] at bits; omega
    have h := ih (e/2) less
    let b : ℕ := if e%2=0 then 1 else 2
    have hb : b=2^(e%2) := by
      by_cases he : e%2=0
      · simp [b,he]
      · simp [b,show e%2=1 by omega]
    have equiv : binaryPower m (f+1) e ≡
        binaryPower m f (e/2)*binaryPower m f (e/2)*b [MOD m] := by
      simp [binaryPower,b,Nat.ModEq]
    apply equiv.trans
    have q : 2^(e/2)*2^(e/2)*b = 2^e := by
      rw [hb,←pow_add,←pow_add]
      congr 1
      omega
    rw [←q]
    exact (h.mul h).mul (Nat.ModEq.refl b)

/-- `3^71`. -/
private abbrev modulus : ℕ := 7509466514979724803946715958257547
/-- `(U 0 + 1)/3`, a unit mod 3. -/
private abbrev target : ℕ := 5937697086402187418220315873703534
private abbrev firstExponent : ℕ := 2892238225311130671080329314366638
/-- `2*3^70`, the order of 2 mod `3^71`. -/
private abbrev period : ℕ := 5006311009986483202631143972171698

private theorem exponents (k : ℕ) : 2^(firstExponent+period*k) ≡ target [MOD modulus] := by
  have startCert := binaryPower_spec modulus 112 firstExponent (by decide)
  have periodCert := binaryPower_spec modulus 112 period (by decide)
  rw [show binaryPower modulus 112 firstExponent=target by decide +kernel] at startCert
  rw [show binaryPower modulus 112 period=1 by decide +kernel] at periodCert
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using startCert.symm.mul (periodCert.symm.pow k)

/-- Cofinal window parameters whose common 76/84-step value is `3*2^h - 1`. -/
private theorem cofinal (L : ℕ) : ∃ q h : ℕ, L<q ∧
    17813091259206562254660947621110601+22528399544939174411840147874772641*q+1=3*2^h := by
  let k := target+modulus*(L+1)
  let h := firstExponent+period*k
  have eq := exponents k
  change 2^h % modulus=target % modulus at eq
  rw [show target%modulus=target by decide] at eq
  have decomposition := Nat.mod_add_div (2^h) modulus
  rw [eq] at decomposition
  have bound : k ≤ 2^h := by
    apply le_trans (b:=h) _ (Nat.lt_two_pow_self.le)
    dsimp [h,firstExponent,period]
    omega
  refine ⟨2^h/modulus,h,?_,?_⟩
  · dsimp [k,target,modulus] at bound
    dsimp [target,modulus] at decomposition ⊢
    omega
  · dsimp [target,modulus] at decomposition ⊢
    omega

private theorem not_covered (q : ℕ) : ¬ SparseOwnerReturns.Covered (195830983421+247669456896*q) := by
  rintro ⟨p, hp, j, hj⟩
  simp only [SparseOwnerReturns.phases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | omega | (simp only at hj; omega) | (norm_num at hj <;> omega)

theorem cofinal_retained (L : ℕ) : ∃ q t : ℕ, L<q ∧
    let m := 195830983421+247669456896*q
    m=8+9*t ∧ t%512=141 ∧ m%59049=53135 ∧ ¬SparseOwnerReturns.Covered m ∧
    OneFamilyRetainedSource.live (SparseOwnerReturns.source m) ∧
    OneFamilyRetainedSource.live (17775933974825563640162480610327327+22481406345591620468079990587523072*q) ∧
    OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ∧
    ¬OneFamilyRetainedSource.live (25309874741499679479840719462751215+32009658644406818986777955348250624*q) ∧
    ¬OneFamilyRetainedSource.live (18474852561391736419769097692421119+23365335863406724328387233481490432*q) := by
  obtain ⟨q, h, large, shape⟩ := cofinal L
  refine ⟨q, 21758998157+27518828544*q, large, ?_⟩
  dsimp only
  have liveSrc : live (16873249827666452986560479641834143+21339772429604545991185303565500416*q) := by
    unfold live
    apply survives
    refine live_prefix (k:=76) (ub:=17813091259206562254660947621110601)
      (us:=22528399544939174411840147874772641) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) shape ?_
    apply Nat.size_le.mpr
    rw [pow_add, show (2:ℕ)^76 = 75557863725914323419136 by norm_num]
    omega
  have liveRow : live (17775933974825563640162480610327327+22481406345591620468079990587523072*q) := by
    unfold live
    apply survives
    refine live_prefix (k:=84) (ub:=17813091259206562254660947621110601)
      (us:=22528399544939174411840147874772641) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) shape ?_
    apply Nat.size_le.mpr
    rw [pow_add, show (2:ℕ)^84 = 19342813113834066795298816 by norm_num]
    omega
  have keep : Keep (SparseOwnerReturns.source (195830983421+247669456896*q)) :=
    (OneFamilyOwnerKeepTwoStarts.keep_iff_row166 _).mpr (by rw [row166_eq]; exact liveRow)
  refine ⟨by omega, by omega, by omega, not_covered q, by rw [source_eq]; exact liveSrc, liveRow, keep,
    deadA q, deadB q⟩

#print axioms smaller_unit_and_drops
#print axioms source_label
#print axioms cofinal_retained
end CollatzConjecture.OneFamilyRow166WindowReturn
