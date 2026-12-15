import Collatz.Community.Ledger.OneFamilyRow166SourceBypass

/-!
# Cofinal strictness of the row-166 source cut (part lean-6b9cf19a3be1)

`cofinal_proper_subsupport_row166`: for every `L` there is `r > L` such that the parent
`b = 203230772397701402472874 + 229766158998662761414656 * (195830983421 + 247669456896 r)`
of the row-166 window owner is in `OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows` but not in
`OneFamilyRow166SourceBypass.SStarAvoidRow166`. So the row-166 cut removes infinitely many parents.

* `window_parent_omitted`: no window parent (any `r`) is in `SStarAvoidRow166`.
* `retained`: cofinally many `r` with `r ≡ 4259431 (mod 3^14)` where the window source is `live` and
  `Keep`. This is the common odd tail of `OneFamilyRow166WindowReturn`, with the exponent certificate
  taken mod `3^85` (exponent `2892238225311130671080329314366638 + 2*3^84*K`) so that the residue of
  `r` mod `3^14` is fixed.
* At that residue the visitor parameter `j = 3316414 + 4194304 r` avoids the double-visitor class
  `1208 mod 2187` and every `OneFamilyVisitorRowSourceBypass.phases` progression (checked by
  `decide +kernel`), and the old row-three start is not `live`
  (`OneFamilyRow166WindowReturn.smaller_unit_and_drops`).
-/

namespace CollatzConjecture.OneFamilyRow166Cofinal
open Function OneFamilyRetainedSource
set_option maxRecDepth 150000
set_option maxHeartbeats 8000000

/-! ## Affine runs (as in `OneFamilyRow166WindowReturn`) -/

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

private theorem source_eq (q : ℕ) : SparseOwnerReturns.source (195830983421+247669456896*q) =
    16873249827666452986560479641834143+21339772429604545991185303565500416*q := by
  unfold SparseOwnerReturns.source; ring

private theorem row166_eq (q : ℕ) : OneFamilyOwnerKeepSource.row166Start (195830983421+247669456896*q) =
    17775933974825563640162480610327327+22481406345591620468079990587523072*q := by
  unfold OneFamilyOwnerKeepSource.row166Start; ring

private theorem not_covered (q : ℕ) : ¬ SparseOwnerReturns.Covered (195830983421+247669456896*q) := by
  rintro ⟨p, hp, j, hj⟩
  simp only [SparseOwnerReturns.phases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | omega | (simp only at hj; omega) | (norm_num at hj <;> omega)

/-! ## Cofinal tails with a fixed residue mod `3^14` -/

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

/-- `3^85`. -/
private abbrev modulus : ℕ := 35917545547686059365808220080151141317043
/-- `2^firstExponent mod 3^85`; it is `target + 3^71 * 4259431`. -/
private abbrev residue : ℕ := 31986060405063690603586982521112775379291
private abbrev firstExponent : ℕ := 2892238225311130671080329314366638
/-- `2*3^84`, the order of 2 mod `3^85`. -/
private abbrev period : ℕ := 23945030365124039577205480053434094211362

private theorem exponents (K : ℕ) : 2^(firstExponent+period*K) ≡ residue [MOD modulus] := by
  have startCert := binaryPower_spec modulus 140 firstExponent (by decide)
  have periodCert := binaryPower_spec modulus 140 period (by decide)
  rw [show binaryPower modulus 140 firstExponent=residue by decide +kernel] at startCert
  rw [show binaryPower modulus 140 period=1 by decide +kernel] at periodCert
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using startCert.symm.mul (periodCert.symm.pow K)

private theorem cofinal (L : ℕ) : ∃ q h : ℕ, L<q ∧ q % 4782969 = 4259431 ∧
    17813091259206562254660947621110601+22528399544939174411840147874772641*q+1=3*2^h := by
  let h := firstExponent+period*(6*(L+1))
  have eq := exponents (6*(L+1))
  change 2^h % modulus=residue % modulus at eq
  rw [show residue%modulus=residue by decide] at eq
  have decomposition := Nat.mod_add_div (2^h) modulus
  rw [eq] at decomposition
  have bound : h < 2^h := Nat.lt_two_pow_self (n := h)
  have big : 35917545547686059365808220080151141317043*(L+2) +
      31986060405063690603586982521112775379291 ≤ h := by
    show _ ≤ 2892238225311130671080329314366638 +
      23945030365124039577205480053434094211362*(6*(L+1))
    omega
  dsimp only [modulus, residue] at decomposition
  refine ⟨4259431+4782969*(2^h/35917545547686059365808220080151141317043), h, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem retained (L : ℕ) : ∃ r : ℕ, L<r ∧ r % 4782969 = 4259431 ∧
    live (SparseOwnerReturns.source (195830983421+247669456896*r)) ∧
    Keep (SparseOwnerReturns.source (195830983421+247669456896*r)) := by
  obtain ⟨q, h, large, res, shape⟩ := cofinal L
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
  exact ⟨q, large, res, by rw [source_eq]; exact liveSrc, keep⟩

/-! ## The residue avoids every excluded visitor progression -/

/-- `(3316414 + 4194304*4259431) % 3^14 = 1205669`. -/
private theorem phase_avoid : ∀ p ∈ OneFamilyVisitorRowSourceBypass.phases,
    p.2 ∣ 4782969 ∧ 1205669 % p.2 ≠ p.1 % p.2 := by
  decide +kernel

open TriplingOneFamilySparseRequests
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private predecessor_contact0 predecessor_contact254 predecessor_contact11400 from
  Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
open private retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

/-- Every incoming request for a row-166 window parent is excluded from `SStarAvoidRow166`. -/
theorem window_parent_omitted (r : ℕ) :
    ¬ OneFamilyRow166SourceBypass.SStarAvoidRow166
      (203230772397701402472874+229766158998662761414656*(195830983421+247669456896*r)) := by
  let m := 195830983421+247669456896*r
  rintro ⟨q,mem,t,_,contact,_,alive,_,offset,_,_,_,_,excluded⟩
  have hit : parent q t=A+S*m := contact
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drops := predecessor_contact0 t m hit
    unfold OneFamilyRetainedSource.live at alive
    rw [drops] at alive
    contradiction
  · subst q
    exact excluded ⟨r,predecessor_contact254 t m hit⟩
  · subst q
    exact offset ⟨214+243*m,predecessor_contact11400 t m hit⟩
  · exact miss_sound A S q h t m hit

/-- At a retained residue the window parent is in the visitor-row support. -/
theorem window_parent_supported (r : ℕ) (res : r % 4782969 = 4259431)
    (alive : live (SparseOwnerReturns.source (195830983421+247669456896*r)))
    (kept : Keep (SparseOwnerReturns.source (195830983421+247669456896*r))) :
    OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows
      (203230772397701402472874+229766158998662761414656*(195830983421+247669456896*r)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 195830983421+247669456896*r := ⟨_, rfl⟩
  rw [← hm] at alive kept ⊢
  let k := 459415627707477489+519400496868360192*m
  have src : source retainedRequest k=SparseOwnerReturns.source m := by
    dsimp [source,retainedRequest,k,SparseOwnerReturns.source];ring
  have par : parent retainedRequest k=203230772397701402472874+229766158998662761414656*m := by
    dsimp [parent,retainedRequest,k];ring
  refine ⟨retainedRequest,request_member,k,by decide,par,by omega,
    src ▸ alive,src ▸ kept,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨i,hit,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=m := by omega
    rw [same, hm] at hit
    rcases hit with h|h|h|h|h
    · exact not_covered r h
    all_goals omega
  · rintro ⟨j,oldLive,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have hj : j = 3316414+4194304*r := by omega
    subst hj
    have drops := OneFamilyRow166WindowReturn.smaller_unit_and_drops r
    dsimp only at drops
    obtain ⟨-,-,-,-,dead,-⟩ := drops
    apply dead
    have arith : 6867465800156068235158248431+7631697331525521036810387456*(3316414+4194304*r) =
        25309874741499679479840719462751215+32009658644406818986777955348250624*r := by ring
    rwa [arith] at oldLive
  · rintro ⟨r',eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨a,s,k',phase,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    obtain ⟨sk, hsk⟩ : ∃ sk, sk = s*k' := ⟨_, rfl⟩
    rw [← hsk] at eq
    have hj : 3316414+4194304*r = a+sk := by omega
    obtain ⟨dvd, ne⟩ := phase_avoid (a,s) phase
    have e2 : (3316414+4194304*r) % 4782969 % s = (3316414+4194304*r) % s :=
      Nat.mod_mod_of_dvd _ dvd
    have e3 : (3316414+4194304*r) % 4782969 = 1205669 := by omega
    apply ne
    show 1205669 % s = a % s
    rw [← e3, e2, hj, hsk, Nat.add_mul_mod_self_left]

/-- The row-166 cut is a strict shrink: cofinally many window parents are in the visitor-row
support and not in the row-166 support. -/
theorem cofinal_proper_subsupport_row166 : ∀ L, ∃ r, L < r ∧
    let b := 203230772397701402472874+229766158998662761414656*(195830983421+247669456896*r)
    OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows b ∧
      ¬OneFamilyRow166SourceBypass.SStarAvoidRow166 b := by
  intro L
  obtain ⟨r, large, res, alive, kept⟩ := retained L
  exact ⟨r, large, window_parent_supported r res alive kept, window_parent_omitted r⟩

#print axioms retained
#print axioms window_parent_omitted
#print axioms window_parent_supported
#print axioms cofinal_proper_subsupport_row166

end CollatzConjecture.OneFamilyRow166Cofinal
