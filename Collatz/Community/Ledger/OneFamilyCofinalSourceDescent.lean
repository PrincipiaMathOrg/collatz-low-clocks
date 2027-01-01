import Collatz.Community.Ledger.OneFamilySourceDescentBypass
import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
import Mathlib.Data.Nat.ModEq

/-! # Cofinal old-support parents omitted by original-source descent (part lean-959543fa67f7)

For `r = 480658269` and `r = 722522973`, and every `M`, a parameter `t > M` with `m = r + 725594112 t`
such that the original owner source `n = SparseOwnerReturns.source m` is live and Keep, the parent
`c = 203230772397701402472874 + 229766158998662761414656 m` lies in the admitted support
`OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows`, and `c` is NOT in
`OneFamilySourceDescentBypass.Support`.

Construction (per ray): fix five more bits of `t` (`t = tb + 32 j`), so the first 71 shortcut steps of
`n = a + s j` are affine with every iterate at least `n` and `T^71 n = ub + 3^70 j`.  Choose `j` with
`ub + 3^70 j + 1 = 3 * 2^h` (`2` generates the units mod `3^69`; `h` even).  Then
* `n` is live: after step 71 an odd run of length `h` rises past the bit length of `n`;
* `n` is Keep through the paper row `(28347,3399,3456)` whose live start reaches the same point after 79 steps;
* `w = 2^(h+1) - 1 < n` is a ternary unit with `T w = 3 * 2^h - 1 = T^71 n`: an earlier retained contact,
  so `RawDescent n` and `owner_parent_omitted` removes `c` from the new support.
-/

namespace CollatzConjecture.OneFamilyCofinalSourceDescent
open OneFamilyRetainedSource Function TriplingOneFamilySparseRequests
open private retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
set_option maxRecDepth 150000
set_option maxHeartbeats 4000000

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

/-- `2^h ≡ tg (mod 3^69)` along a whole residue class of exponents, with `h` even, gives cofinal `j`. -/
private theorem cofinal_gen (ub tg e : ℕ) (cert : binaryPower 834385168331080533771857328695283 110 e = tg) (bits : e < 2^110)
    (tgt : ub+1 = 3*tg) (small : tg < 834385168331080533771857328695283) (ev : e%2=0) (M : ℕ) :
    ∃ j h : ℕ, M≤j ∧ ub+2503155504993241601315571986085849*j+1 = 3*2^h ∧ h%2=0 := by
  have periodCert := binaryPower_spec 834385168331080533771857328695283 110 556256778887387022514571552463522 (by norm_num)
  rw [show binaryPower 834385168331080533771857328695283 110 556256778887387022514571552463522 = 1 by decide +kernel] at periodCert
  have startCert := binaryPower_spec 834385168331080533771857328695283 110 e bits
  rw [cert] at startCert
  let k := tg+834385168331080533771857328695283*M
  let h := e+556256778887387022514571552463522*k
  have eq : 2^h ≡ tg [MOD 834385168331080533771857328695283] := by
    change 2^(e+556256778887387022514571552463522*k) ≡ tg [MOD 834385168331080533771857328695283]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using startCert.symm.mul (periodCert.symm.pow k)
  change 2^h % 834385168331080533771857328695283 = tg % 834385168331080533771857328695283 at eq
  rw [Nat.mod_eq_of_lt small] at eq
  have decomposition := Nat.mod_add_div (2^h) 834385168331080533771857328695283
  rw [eq] at decomposition
  have bound : k ≤ 2^h := by
    apply le_trans (b:=h) _ (Nat.lt_two_pow_self.le)
    dsimp [h]
    omega
  refine ⟨2^h/834385168331080533771857328695283,h,?_,?_,?_⟩
  · dsimp [k] at bound
    omega
  · omega
  · dsimp [h]
    omega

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

/-- A prefix that lands on `3 * 2^h - 1` keeps the whole orbit up to the bit length at least the start. -/
private theorem live_prefix {k a s j h ub us : ℕ} (good : Prefix k a s) (depth : 2≤k)
    (base : shortcutStep^[k] a=ub) (slope : shortcutSlope k a*(s/2^k)=us)
    (shape : ub+us*j+1=3*2^h) :
    ∀ i ≤ Nat.size (a+s*j), a+s*j ≤ shortcutStep^[i] (a+s*j) := by
  have at_k : shortcutStep^[k] (a+s*j) = ub+us*j := by
    rw [affine_run k a s j (good ⟨k,by omega⟩).1,base,slope]
  have low : a+s*j ≤ ub+us*j := at_k ▸ prefix_ge good j k le_rfl
  have horizon : Nat.size (a+s*j) ≤ h+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have : (2:ℕ)^2 = 4 := by norm_num
    rw [this]
    omega
  intro i hi
  by_cases early : i≤k
  · exact prefix_ge good j i early
  have hz : i-k≤h := by omega
  have clock : i=(i-k)+k := by omega
  have hp : 2^(i-k)*(3*2^(h-(i-k)))=3*2^h := by
    rw [show 2^(i-k)*(3*2^(h-(i-k))) = 3*(2^(i-k)*2^(h-(i-k))) by ring, ←pow_add,
      show i-k+(h-(i-k)) = h by omega]
  have positive : 0<3*2^(h-(i-k)) := by positivity
  have hu : ub+us*j=2^(i-k)*(3*2^(h-(i-k)))-1 := by rw [hp]; omega
  rw [clock,Function.iterate_add_apply,at_k,hu,odd_run (i-k) _ positive]
  have ge := Nat.mul_le_mul_right (3*2^(h-(i-k))) (Nat.pow_le_pow_left (by decide : 2≤3) (i-k))
  omega

private theorem row_member : (28347,3399,3456) ∈ rows := by
  apply List.mem_flatMap.mpr
  exact ⟨(1+4*138258,15,24),by decide +kernel,by decide +kernel⟩

private theorem row_term : term (28347,3399,3456) = some (26031,13122) := by decide +kernel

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

/-- A power `2^(h+1)` with `h` even is `2` mod `3`. -/
private theorem unit_of_even (h : ℕ) (ev : h%2=0) : (2^(h+1)-1)%3 ≠ 0 := by
  obtain ⟨q,rfl⟩ : ∃ q, h=2*q := ⟨h/2,by omega⟩
  have : 2^(2*q+1)%3 = 2 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have pos : 1 ≤ 2^(2*q+1) := Nat.one_le_two_pow
  omega

/-- Ray `r = 480658269`: `t = 26 + 32 j`, `m = 19346105181 + 23219011584 j`, `n = A + S j`. -/
private theorem rayA (M : ℕ) : ∃ t : ℕ, M<t ∧ let m:=480658269+725594112*t
    let c:=203230772397701402472874+229766158998662761414656*m
    M<c ∧ OneFamilyRetainedSource.live (SparseOwnerReturns.source m) ∧
    OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ∧
    OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows c ∧ ¬OneFamilySourceDescentBypass.Support c := by
  obtain ⟨j,h,large,shape,ev⟩ := cofinal_gen 2085631832820248104778039145044396 695210610940082701592679715014799 50197940709354746748033690453214 (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) M
  refine ⟨26+32*j,by omega,?_⟩
  dsimp only
  rw [show 480658269+725594112*(26+32*j) = 19346105181+23219011584*j by ring]
  have ns : SparseOwnerReturns.source (19346105181+23219011584*j) = 1666905104709648822402579275027103+2000603665275426186673622209265664*j := by
    unfold SparseOwnerReturns.source; ring
  have nsafe := live_prefix (k:=71) (a:=1666905104709648822402579275027103) (s:=2000603665275426186673622209265664) (j:=j) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) shape
  have xsafe := live_prefix (k:=79) (a:=1756081097965720570103128783567647) (s:=2107631844899214418882499117580288) (j:=j) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) shape
  have hn : live (SparseOwnerReturns.source (19346105181+23219011584*j)) := by
    unfold live; rw [ns]; exact survives _ _ _ nsafe
  have xs : start (28347,3399,3456)+stride (28347,3399,3456)*(127031329424603629203061977976+152461794335880672662217818112*j) = 1756081097965720570103128783567647+2107631844899214418882499117580288*j := by
    dsimp [start,stride]; ring
  have hx : live (start (28347,3399,3456)+stride (28347,3399,3456)*(127031329424603629203061977976+152461794335880672662217818112*j)) := by
    unfold live; rw [xs]; exact survives _ _ _ xsafe
  have kept : Keep (SparseOwnerReturns.source (19346105181+23219011584*j)) := by
    refine Or.inr (Or.inr ⟨(28347,3399,3456),row_member,26031,13122,row_term,127031329424603629203061977976+152461794335880672662217818112*j,?_,hx,?_⟩)
    · rw [ns]; ring
    · rw [xs,ns]; omega
  have descent : OneFamilySourceDescentBypass.RawDescent (SparseOwnerReturns.source (19346105181+23219011584*j)) := by
    have hpow : (2:ℕ)^(h+1) = 2*2^h := by rw [pow_succ]; ring
    have pos : 0 < 2^h := Nat.two_pow_pos h
    refine ⟨2^(h+1)-1,71,1,by omega,?_,Or.inr (Or.inl (unit_of_even h ev)),?_⟩
    · rw [ns]; omega
    · rw [ns,affine_run 71 1666905104709648822402579275027103 2000603665275426186673622209265664 j (by decide +kernel),
        show shortcutStep^[71] 1666905104709648822402579275027103 = 2085631832820248104778039145044396 by decide +kernel,
        show shortcutSlope 71 1666905104709648822402579275027103*(2000603665275426186673622209265664/2^71) = 2503155504993241601315571986085849 by decide +kernel]
      have run := odd_run 1 (2^h) pos
      rw [show (2:ℕ)^1*2^h = 2^(h+1) by rw [pow_succ]; ring, pow_one] at run
      rw [run]
      omega
  refine ⟨by omega,hn,kept,?_,OneFamilySourceDescentBypass.owner_parent_omitted _ descent⟩
  have src : source retainedRequest (459415627707477489+519400496868360192*(19346105181+23219011584*j)) =
      SparseOwnerReturns.source (19346105181+23219011584*j) := by
    unfold SparseOwnerReturns.source
    dsimp [source,retainedRequest]
    ring
  have inj : ∀ x y : ℕ, SparseOwnerReturns.source x = SparseOwnerReturns.source y → x = y := by
    intro x y e
    unfold SparseOwnerReturns.source at e
    omega
  refine ⟨retainedRequest,request_member,459415627707477489+519400496868360192*(19346105181+23219011584*j),by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [parent,retainedRequest]
    ring
  · omega
  · rw [src]; exact hn
  · rw [src]; exact kept
  · rintro ⟨k,eq⟩
    rw [src,ns] at eq
    have e2 := congrArg (fun q : ℕ => q%2^54) eq
    try simp only at e2
    omega
  · rintro ⟨m',hm,eq⟩
    rw [src] at eq
    have mm := inj _ _ eq
    rcases hm with ⟨p,mem,k,hk⟩ | hm | hm | hm | hm
    · simp only [SparseOwnerReturns.phases,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e|e|e|e|e|e|e|e|e|e|e <;> subst e <;> dsimp only at hk <;> omega
    all_goals omega
  · rintro ⟨j',_,eq⟩
    rw [src] at eq
    have := inj _ _ eq
    omega
  · rintro ⟨r',eq⟩
    rw [src] at eq
    have := inj _ _ eq
    omega
  · rintro ⟨a',s',k',_,eq⟩
    rw [src] at eq
    have := inj _ _ eq
    generalize a'+s'*k' = X at this
    omega

/-- Ray `r = 722522973`: `t = 15 + 32 j`, `m = 11606434653 + 23219011584 j`, `n = A + S j`. -/
private theorem rayB (M : ℕ) : ∃ t : ℕ, M<t ∧ let m:=722522973+725594112*t
    let c:=203230772397701402472874+229766158998662761414656*m
    M<c ∧ OneFamilyRetainedSource.live (SparseOwnerReturns.source m) ∧
    OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ∧
    OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows c ∧ ¬OneFamilySourceDescentBypass.Support c := by
  obtain ⟨j,h,large,shape,ev⟩ := cofinal_gen 1251246664489167571006181816349113 417082221496389190335393938783038 421035793300946095091081392095562 (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) M
  refine ⟨15+32*j,by omega,?_⟩
  dsimp only
  rw [show 722522973+725594112*(15+32*j) = 11606434653+23219011584*j by ring]
  have ns : SparseOwnerReturns.source (11606434653+23219011584*j) = 1000037216284506760178038538605215+2000603665275426186673622209265664*j := by
    unfold SparseOwnerReturns.source; ring
  have nsafe := live_prefix (k:=71) (a:=1000037216284506760178038538605215) (s:=2000603665275426186673622209265664) (j:=j) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) shape
  have xsafe := live_prefix (k:=79) (a:=1053537149665982430475629077707551) (s:=2107631844899214418882499117580288) (j:=j) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) shape
  have hn : live (SparseOwnerReturns.source (11606434653+23219011584*j)) := by
    unfold live; rw [ns]; exact survives _ _ _ nsafe
  have xs : start (28347,3399,3456)+stride (28347,3399,3456)*(76210731312643404982322705272+152461794335880672662217818112*j) = 1053537149665982430475629077707551+2107631844899214418882499117580288*j := by
    dsimp [start,stride]; ring
  have hx : live (start (28347,3399,3456)+stride (28347,3399,3456)*(76210731312643404982322705272+152461794335880672662217818112*j)) := by
    unfold live; rw [xs]; exact survives _ _ _ xsafe
  have kept : Keep (SparseOwnerReturns.source (11606434653+23219011584*j)) := by
    refine Or.inr (Or.inr ⟨(28347,3399,3456),row_member,26031,13122,row_term,76210731312643404982322705272+152461794335880672662217818112*j,?_,hx,?_⟩)
    · rw [ns]; ring
    · rw [xs,ns]; omega
  have descent : OneFamilySourceDescentBypass.RawDescent (SparseOwnerReturns.source (11606434653+23219011584*j)) := by
    have hpow : (2:ℕ)^(h+1) = 2*2^h := by rw [pow_succ]; ring
    have pos : 0 < 2^h := Nat.two_pow_pos h
    refine ⟨2^(h+1)-1,71,1,by omega,?_,Or.inr (Or.inl (unit_of_even h ev)),?_⟩
    · rw [ns]; omega
    · rw [ns,affine_run 71 1000037216284506760178038538605215 2000603665275426186673622209265664 j (by decide +kernel),
        show shortcutStep^[71] 1000037216284506760178038538605215 = 1251246664489167571006181816349113 by decide +kernel,
        show shortcutSlope 71 1000037216284506760178038538605215*(2000603665275426186673622209265664/2^71) = 2503155504993241601315571986085849 by decide +kernel]
      have run := odd_run 1 (2^h) pos
      rw [show (2:ℕ)^1*2^h = 2^(h+1) by rw [pow_succ]; ring, pow_one] at run
      rw [run]
      omega
  refine ⟨by omega,hn,kept,?_,OneFamilySourceDescentBypass.owner_parent_omitted _ descent⟩
  have src : source retainedRequest (459415627707477489+519400496868360192*(11606434653+23219011584*j)) =
      SparseOwnerReturns.source (11606434653+23219011584*j) := by
    unfold SparseOwnerReturns.source
    dsimp [source,retainedRequest]
    ring
  have inj : ∀ x y : ℕ, SparseOwnerReturns.source x = SparseOwnerReturns.source y → x = y := by
    intro x y e
    unfold SparseOwnerReturns.source at e
    omega
  refine ⟨retainedRequest,request_member,459415627707477489+519400496868360192*(11606434653+23219011584*j),by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [parent,retainedRequest]
    ring
  · omega
  · rw [src]; exact hn
  · rw [src]; exact kept
  · rintro ⟨k,eq⟩
    rw [src,ns] at eq
    have e2 := congrArg (fun q : ℕ => q%2^54) eq
    try simp only at e2
    omega
  · rintro ⟨m',hm,eq⟩
    rw [src] at eq
    have mm := inj _ _ eq
    rcases hm with ⟨p,mem,k,hk⟩ | hm | hm | hm | hm
    · simp only [SparseOwnerReturns.phases,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e|e|e|e|e|e|e|e|e|e|e <;> subst e <;> dsimp only at hk <;> omega
    all_goals omega
  · rintro ⟨j',_,eq⟩
    rw [src] at eq
    have := inj _ _ eq
    omega
  · rintro ⟨r',eq⟩
    rw [src] at eq
    have := inj _ _ eq
    omega
  · rintro ⟨a',s',k',_,eq⟩
    rw [src] at eq
    have := inj _ _ eq
    generalize a'+s'*k' = X at this
    omega

/-- For either literal ray and every bound `M`: an original live, Keep owner source whose parent is in the
admitted visitor-row support but not in the source-descent support. -/
theorem cofinal_difference (r M : ℕ) (ray : r=480658269 ∨ r=722522973) :
    ∃ t : ℕ, M<t ∧ let m:=r+725594112*t
      let c:=203230772397701402472874+229766158998662761414656*m
      M<c ∧ OneFamilyRetainedSource.live (SparseOwnerReturns.source m) ∧
      OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ∧
      OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows c ∧ ¬OneFamilySourceDescentBypass.Support c := by
  rcases ray with rfl | rfl
  · exact rayA M
  · exact rayB M

#print axioms cofinal_difference
end CollatzConjecture.OneFamilyCofinalSourceDescent
