import Collatz.Community.Ledger.OriginalSparseTowerZero
import Collatz.Community.Ledger.TriplingSignedEvenBudget
import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Ledger.TriplingSignedThreeBasin

/-! The original sparse price excludes both arms of a direct signed
same-cofactor purchase of the low-grade gap-three endpoint. -/
namespace CollatzConjecture.Profile214SameCofactorTariff

open Function TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open TriplingSignedEvenBudget
open OriginalSparseFirstFailure (Sparse)
open ThreeXMinusOneFiniteCheck (C)

abbrev candidate (d p w a : ℕ) : ℕ := 2^d*3^p*w-a

private theorem parent_price {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) :
    9*(10+144*k)+102=6*(2^(h+12)*w) := by
  rw [show h+12=(h+9)+3 by omega,pow_add,show 2^(h+9)*2^3*w=8*(2^(h+9)*w) by norm_num <;> ring]
  omega

private theorem phase_positive {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) : 0<w := by
  by_contra! bad
  simp [show w=0 by omega] at phase

private theorem rank_ge (b : ℕ) : b≤V b := by
  unfold V rank
  split_ifs
  · exact le_rfl
  · omega

/-- The positive lift of a prefix ending at minus one reaches its exact
ordinary tower, after using the remaining binary precision. -/
theorem signed_tower_exit {a d l o p w : ℕ} (wpos : 0<w)
    (room : l≤d) (lift : a<2^d*3^p*w) (cert : TriplingSignedClock a 1 l o) :
    shortcutStep^[d] (candidate d p w a)=3^(p+o+(d-l))*w-1 := by
  let r := d-l
  have clock : l+r=d := by dsimp [r]; omega
  have form : 2^d*3^p*w=2^l*(2^r*(3^p*w)) := by rw [←clock,pow_add]; ring
  have under : a<2^l*(2^r*(3^p*w)) := form ▸ lift
  have first := triplingSignedClock_replay cert under
  have middle : 3^o*(2^r*(3^p*w))=2^r*(3^(p+o)*w) := by rw [pow_add]; ring
  rw [←form,middle] at first
  have finish := AdjacentMergeRow18717.odd_run r (3^(p+o)*w) (by positivity)
  have elapsed : shortcutStep^[l+r] (2^d*3^p*w-a)=3^r*(3^(p+o)*w)-1 := by
    rw [Nat.add_comm l r,iterate_add_apply,first,finish]
  rw [clock,show 3^r*(3^(p+o)*w)=3^(p+o+r)*w by rw [pow_add]; ring] at elapsed
  exact elapsed

private theorem same_grade {g g' w : ℕ} (wp : 0<w)
    (same : 3^g*w-1=3^g'*w-1) : g=g' := by
  have l : 0<3^g*w := by positivity
  have r : 0<3^g'*w := by positivity
  apply Nat.pow_right_injective (by decide : 2≤3)
  apply Nat.eq_of_mul_eq_mul_right wp
  change 3^g*w=3^g'*w
  omega

private theorem grade_and_budget {a l o : ℕ} (cert : TriplingSignedClock a 1 l o) :
    o≤l ∧ a≤2^(l-o) := by
  have bound := evens_le l a
  have exactOdds := (of_signed_clock cert).2
  exact ⟨by omega,offset_le cert⟩

private theorem candidate_lower_bound {d p w a H e : ℕ} (paidPos : 0<candidate d p w a)
    (grade : d+p=H+e) (cost : a≤2^e) : 2^e*(2^H*w-1)≤candidate d p w a := by
  have scale : 2^e*(2^H*w)≤2^d*3^p*w := by
    have m : 2^p≤3^p := Nat.pow_le_pow_left (by decide) _
    have lhs : 2^e*(2^H*w)=2^d*2^p*w := by rw [←Nat.mul_assoc,←pow_add,show e+H=d+p by omega,pow_add]
    rw [lhs]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m)
  have sum : candidate d p w a+a=2^d*3^p*w := by dsimp [candidate] at *; omega
  rw [Nat.mul_sub,mul_one]
  omega

private theorem direct_upper_price {d p w a H e : ℕ} (paidPos : 0<candidate d p w a)
    (grade : d+p=H+e) (cost : 9*a+1≤2^e) :
    2^e*(9*(2^H*w)-1)+1≤9*candidate d p w a := by
  have scale : 2^e*(2^H*w)≤2^d*3^p*w := by
    have m : 2^p≤3^p := Nat.pow_le_pow_left (by decide) _
    have lhs : 2^e*(2^H*w)=2^d*2^p*w := by rw [←Nat.mul_assoc,←pow_add,show e+H=d+p by omega,pow_add]
    rw [lhs]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m)
  have sum : candidate d p w a+a=2^d*3^p*w := by dsimp [candidate] at *; omega
  rw [Nat.mul_sub,mul_one,show 2^e*(9*(2^H*w))=9*(2^e*(2^H*w)) by ring]
  omega

private theorem upper_budget_table : ∀ a : Fin 29,
    landing 264 8 (9*a.val+1)=
      if a.val=0 then some 0 else if a.val=7 then some 6 else
      if a.val=13 ∨ a.val=19 then some 8 else none := by decide +kernel

private theorem upper_cases {a l o : ℕ} (cert : TriplingSignedClock (9*a+1) 1 l o)
    (few : l-o≤8) :
    (a=0 ∧ l-o=0) ∨ (a=7 ∧ l-o=6) ∨ (a=13 ∧ l-o=8) ∨ (a=19 ∧ l-o=8) := by
  obtain ⟨hit,odd⟩ := of_signed_clock cert
  have e : evens l (9*a+1)=l-o := by have := evens_le l (9*a+1); omega
  have aval : a<29 := by
    have bound := offset_le cert
    have power : (2:ℕ)^(l-o)≤2^8 := Nat.pow_le_pow_right (by decide) few
    norm_num at power
    omega
  have run := landing_complete (E:=8) (fuel:=264) (by omega : 0<9*a+1) hit (by omega) (by norm_num <;> omega)
  have tab := upper_budget_table ⟨a,aval⟩
  change landing 264 8 (9*a+1)=_ at tab
  rw [e,tab] at run
  change (if a=0 then some 0 else if a=7 then some 6 else
    if a=13 ∨ a=19 then some 8 else none)=some (l-o) at run
  split_ifs at run <;> simp_all

private theorem lower_cases {a l o : ℕ} (cert : TriplingSignedClock a 1 l o)
    (few : l-o≤6) (offsets : a=6 ∨ a=22 ∨ a=38 ∨ a=54) :
    (a=6 ∧ l-o=3) ∨ (a=22 ∧ l-o=5) := by
  obtain ⟨hit,odd⟩ := of_signed_clock cert
  have e : evens l a=l-o := by have := evens_le l a; omega
  have run := landing_complete (E:=6) (fuel:=70) (by omega : 0<a) hit (by omega) (by norm_num <;> omega)
  rw [e] at run
  rcases offsets with rfl|rfl|rfl|rfl
  · rw [show landing 70 6 6=some 3 by decide +kernel] at run
    exact Or.inl ⟨rfl,(Option.some.inj run).symm⟩
  · rw [show landing 70 6 22=some 5 by decide +kernel] at run
    exact Or.inr ⟨rfl,(Option.some.inj run).symm⟩
  · rw [show landing 70 6 38=none by decide +kernel] at run
    contradiction
  · rw [show landing 70 6 54=none by decide +kernel] at run
    contradiction

private theorem phase_residue {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) : (2^(h+9)*w)%9=4 := by
  rw [←phase]
  omega

private theorem candidate_add {d p w a : ℕ} (pos : 0<candidate d p w a) :
    candidate d p w a+a=2^d*3^p*w := by dsimp [candidate] at *; omega

/-- Modulo nine without using negative powers of two. -/
private theorem modular_balance {h k w d p a e K : ℕ} (phase : 4+27*k=2^(h+9)*w)
    (cpos : 0<candidate d p w a) (admit : (candidate d p w a)%9=1)
    (grade : K+p+d=h+9+e) : (2^(K+p)*(1+a))%9=(2^e*3^p*4)%9 := by
  have L : candidate d p w a + a ≡ 1+a [MOD 9] :=
    (show candidate d p w a ≡ 1 [MOD 9] from by simpa [Nat.ModEq] using admit).add_right a
  have R : 2^(h+9)*w ≡ 4 [MOD 9] := by simpa [Nat.ModEq] using phase_residue phase
  have eq : 2^(K+p)*(candidate d p w a+a)=2^e*3^p*(2^(h+9)*w) := by
    rw [candidate_add cpos,show 2^(K+p)*(2^d*3^p*w)=2^(K+p+d)*(3^p*w) by rw [pow_add]; ring,
      grade,pow_add]
    ring
  have mid : 2^(K+p)*(candidate d p w a+a) ≡ 2^e*3^p*(2^(h+9)*w) [MOD 9] := by rw [eq]
  exact ((L.mul_left (2^(K+p))).symm.trans mid).trans (R.mul_left (2^e*3^p))

private theorem two_ternary_divisibility {d p w a : ℕ} (pos : 0<candidate d p w a) (p2 : 2≤p) :
    9∣candidate d p w a+a := by
  have pow : (9:ℕ)∣3^p := by simpa only [show (3:ℕ)^2=9 by decide] using Nat.pow_dvd_pow 3 p2
  rw [candidate_add pos,show 2^d*3^p*w=3^p*(2^d*w) by ring]
  exact pow.trans (Nat.dvd_mul_right _ _)

private theorem sparse_mod16 {c : ℕ} (s : OriginalSparseFirstFailure.Sparse c) : c%16=10 := by
  have form := TriplingSparsePivotWallet.sparse_index s
  change c=10+144*(c/144) at form
  omega

/-- Direct signed lower-arm purchases of the smaller-grade endpoint are
incompatible with the original price and admission condition. -/
theorem no_lower {h k w d p a l odds : ℕ} (phase : 4+27*k=2^(h+9)*w)
    (cpos : 0<candidate d p w a) (admit : (candidate d p w a)%9=1)
    (cheap : V (candidate d p w a)<10+144*k) (room : l≤d)
    (cert : TriplingSignedClock a 1 l odds)
    (lands : shortcutStep^[d] (candidate d p w a)=3^(h+5)*w-1) : False := by
  let e := l-odds
  let M := 2^(h+5)*w
  let X := 2^(h+12)*w
  have wp := phase_positive phase
  have aBound : a≤2^e := (grade_and_budget cert).2
  have oBound : odds≤l := (grade_and_budget cert).1
  have lifted : a<2^d*3^p*w := by dsimp [candidate] at cpos; omega
  have landed := signed_tower_exit wp room lifted cert
  have exp := same_grade wp (landed.symm.trans lands)
  have grade : d+p=h+5+e := by dsimp [e]; omega
  have lo : 2^e*(M-1)≤candidate d p w a := candidate_lower_bound cpos grade aBound
  have Xform : X=128*M := by dsimp [X,M]; rw [show h+12=(h+5)+7 by omega,pow_add]; norm_num <;> ring
  have Xmin : 4096≤X := by
    have bound : (2:ℕ)^12≤2^(h+12) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by simpa using bound : 4096≤2^(h+12)).trans (Nat.le_mul_of_pos_right _ wp)
  have Bform : 9*(10+144*k)+102=6*X := parent_price phase
  have cost : candidate d p w a<10+144*k := (rank_ge _).trans_lt cheap
  have small : e≤6 := by
    by_contra! many
    have p128 : (128:ℕ)≤2^e := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 7≤e)
    have above := (Nat.mul_le_mul_right (M-1) p128).trans lo
    rw [Nat.mul_sub,mul_one,←Xform] at above
    omega
  have mBound : M-1≤candidate d p w a := by
    have epos : 0<2^e := by positivity
    have := Nat.le_mul_of_pos_left (M-1) epos
    exact this.trans lo
  have sC : OriginalSparseFirstFailure.Sparse (candidate d p w a) := by
    by_contra notSparse
    change ¬ (TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests (candidate d p w a) = true) at notSparse
    unfold V rank at cheap
    rw [if_neg notSparse] at cheap
    omega
  have r16 := sparse_mod16 sC
  have sum := candidate_add cpos
  by_cases near : d≤3
  · have p2 : 2≤p := by omega
    have bot := two_ternary_divisibility cpos p2
    have eBound : e≤3 := by dsimp [e]; omega
    have aEight : a≤8 := aBound.trans (by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) eBound)
    have aEq : a=8 := by omega
    have dEq : d=3 := by
      by_contra! fewer
      have power : (2:ℕ)^e≤2^2 := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
      norm_num at power
      omega
    have scale : 2^d*3^p*w=8*(3^p*w) := by rw [dEq]; norm_num <;> ring
    rw [scale] at sum
    omega
  · have mod16 : 16∣candidate d p w a+a := by
      rw [sum]
      have hd : (16:ℕ)∣2^d := Nat.pow_dvd_pow 2 (by omega : 4≤d)
      exact hd.trans ((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _))
    have a64 : a≤64 := aBound.trans (by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) small)
    have options : a=6 ∨ a=22 ∨ a=38 ∨ a=54 := by omega
    have cases := lower_cases cert small options
    have mod := modular_balance (e:=e) (K:=4) phase cpos admit (by omega)
    by_cases p2 : 2≤p
    · have bad := two_ternary_divisibility cpos p2
      omega
    · have pn : p=0 ∨ p=1 := by omega
      rcases cases with ⟨rfl,ev⟩|⟨rfl,ev⟩ <;>
        rcases pn with rfl|rfl <;> rw [show e=l-odds from rfl,ev] at mod <;> norm_num at mod

/-- The same exact exclusion for a direct signed upper-arm purchase. -/
theorem no_upper {h k w d p a l odds : ℕ} (phase : 4+27*k=2^(h+9)*w)
    (cpos : 0<candidate d p w a) (admit : (candidate d p w a)%9=1)
    (cheap : V (candidate d p w a)<10+144*k) (room : l≤d)
    (cert : TriplingSignedClock (9*a+1) 1 l odds)
    (lands : shortcutStep^[d] (9*candidate d p w a-1)=3^(h+5)*w-1) : False := by
  let e := l-odds
  let M := 2^(h+3)*w
  let X := 2^(h+12)*w
  have wp := phase_positive phase
  have aBound : 9*a+1≤2^e := (grade_and_budget cert).2
  have oBound : odds≤l := (grade_and_budget cert).1
  have mass : 2^d*3^(p+2)*w=9*(2^d*3^p*w) := by rw [pow_add]; norm_num <;> ring
  have sum := candidate_add cpos
  have lifted : 9*a+1<2^d*3^(p+2)*w := by rw [mass,←sum]; omega
  have representation : 9*candidate d p w a-1=candidate d (p+2) w (9*a+1) := by
    change 9*candidate d p w a-1=2^d*3^(p+2)*w-(9*a+1)
    rw [mass,←sum]
    omega
  rw [representation] at lands
  have landing := signed_tower_exit wp room lifted cert
  have exp := same_grade wp (landing.symm.trans lands)
  have grade : d+p=h+3+e := by dsimp [e]; omega
  have lo : 2^e*(9*M-1)+1≤9*candidate d p w a := direct_upper_price cpos grade aBound
  have Xform : X=512*M := by dsimp [X,M]; rw [show h+12=(h+3)+9 by omega,pow_add]; norm_num <;> ring
  have Xmin : 4096≤X := by
    have bound : (2:ℕ)^12≤2^(h+12) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by simpa using bound : 4096≤2^(h+12)).trans (Nat.le_mul_of_pos_right _ wp)
  have Bform : 9*(10+144*k)+102=6*X := parent_price phase
  have cost : candidate d p w a<10+144*k := (rank_ge _).trans_lt cheap
  have small : e≤8 := by
    by_contra! many
    have p512 : (512:ℕ)≤2^e := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 9≤e)
    have above := (Nat.mul_le_mul_right (9*M-1) p512).trans (Nat.le_of_lt (by omega : 2^e*(9*M-1)<9*candidate d p w a))
    rw [Nat.mul_sub,mul_one,show 512*(9*M)=9*X by rw [Xform]; ring] at above
    omega
  have cases := upper_cases cert small
  have mod := modular_balance (e:=e) (K:=6) phase cpos admit (by omega)
  by_cases p2 : 2≤p
  · have bad := two_ternary_divisibility cpos p2
    omega
  · have pn : p=0 ∨ p=1 := by omega
    rcases cases with ⟨rfl,ev⟩|⟨rfl,ev⟩|⟨rfl,ev⟩|⟨rfl,ev⟩ <;>
      rcases pn with rfl|rfl <;> rw [show e=l-odds from rfl,ev] at mod <;> norm_num at mod

/-- At the unchanged original sparse rank, neither direct signed arm can
purchase the lower-grade endpoint of the gap-three adapter. -/
theorem exclude_paid_helper {h k w d p a : ℕ} (phase : 4+27*k=2^(h+9)*w)
    (sB : Sparse (10+144*k)) (cpos : 0<candidate d p w a)
    (admit : (candidate d p w a)%9=1)
    (cheap : V (candidate d p w a)<V (10+144*k)) :
    ¬ (∃ l odds, l≤d ∧ TriplingSignedClock a 1 l odds ∧
      shortcutStep^[d] (candidate d p w a)=3^(h+5)*w-1) ∧
    ¬ (∃ l odds, l≤d ∧ TriplingSignedClock (9*a+1) 1 l odds ∧
      shortcutStep^[d] (9*candidate d p w a-1)=3^(h+5)*w-1) := by
  have rankB : V (10+144*k)=10+144*k := rank_at_sparse sB
  rw [rankB] at cheap
  constructor
  · rintro ⟨l, odds, room, cert, lands⟩
    exact no_lower phase cpos admit cheap room cert lands
  · rintro ⟨l, odds, room, cert, lands⟩
    exact no_upper phase cpos admit cheap room cert lands

#print axioms signed_tower_exit
#print axioms no_lower
#print axioms no_upper
#print axioms exclude_paid_helper

end CollatzConjecture.Profile214SameCofactorTariff
