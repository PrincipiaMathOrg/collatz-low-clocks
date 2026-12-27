import Collatz.Community.Ledger.OneFamilyThirdRowSourceBypass

/-! # Third-row phases: S2 is a proper subset of S1 at every phase (part lean-626741b52ce7)

For each of the 79 phases `(a,s)` of `OneFamilyVisitorThirdRowPayments.phases` there is `r` with
`10 ≤ r ≤ 2727` such that the parent `c = 203230772397701402472874 + 229766158998662761414656 m` at
`m = 331967564 + 387420489 (a + s r)` lies in `OneFamilyRow166SourceBypass.SStarAvoidRow166` (S1) but not in
`OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow` (S2).

* `table`: one witness row `(a, s, r, k1, k2, k3)` per phase (`table_phases`: in the order of `phases`); the
  `k`'s are the bit lengths of the source, its row-166 start and the row-three visitor.
* `Good`: the decidable guard list at one row; `table_good` checks all 79 rows with one kernel computation.
* `old_of`: S1 membership through the retained paper request from the guards at a row-three visitor index
  `j` (`m = 53135 + 59049 j`); `not_third`: no third-row parent is in S2 (the `owner_parent_omitted`
  template: `q0` dead, `q254` hits the phase, `q11400` on the offset, others by `miss_sound`).
* `strict_phase`, `strict`.

The witnesses are all ForwardPaid (checked in Python, not stated here), so this is strictness of the parent
sets, not of the unpaid support.
-/

namespace CollatzConjecture.OneFamilyThirdRowStrict
open OneFamilyRetainedSource TriplingOneFamilySparseRequests
open private retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private predecessor_contact0 predecessor_contact254 predecessor_contact11400 from
  Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
set_option maxRecDepth 150000
set_option maxHeartbeats 40000000

private theorem size_eq {n K : ℕ} (lo : 2^(K-1) ≤ n) (hi : n < 2^K) (pos : 0 < K) : Nat.size n = K := by
  apply le_antisymm (Nat.size_le.mpr hi)
  have := Nat.lt_size.mpr lo
  omega

/-- Row-three visitor index of the third-row parameter. -/
def jOf (a s r : ℕ) : ℕ := 5621+6561*(a+s*r)

def Good (a s r k1 k2 k3 : ℕ) : Prop :=
  10 ≤ r ∧ r ≤ 2727 ∧
  (∀ p ∈ SparseOwnerReturns.phases, (53135+59049*jOf a s r) % 2^p.2 ≠ p.1 % 2^p.2) ∧
  (53135+59049*jOf a s r) % 247669456896 ≠ 195830983421 ∧
  jOf a s r % 2187 ≠ 1208 ∧
  (∀ p ∈ OneFamilyVisitorRowSourceBypass.phases, jOf a s r % p.2 ≠ p.1 % p.2) ∧
  (0 < k1 ∧ 2^(k1-1) ≤ SparseOwnerReturns.source (53135+59049*jOf a s r) ∧
    SparseOwnerReturns.source (53135+59049*jOf a s r) < 2^k1 ∧
    drops (SparseOwnerReturns.source (53135+59049*jOf a s r)) k1
      (SparseOwnerReturns.source (53135+59049*jOf a s r)) = false) ∧
  (0 < k2 ∧ 2^(k2-1) ≤ OneFamilyOwnerKeepSource.row166Start (53135+59049*jOf a s r) ∧
    OneFamilyOwnerKeepSource.row166Start (53135+59049*jOf a s r) < 2^k2 ∧
    drops (OneFamilyOwnerKeepSource.row166Start (53135+59049*jOf a s r)) k2
      (OneFamilyOwnerKeepSource.row166Start (53135+59049*jOf a s r)) = false) ∧
  (0 < k3 ∧ 2^(k3-1) ≤ 6867465800156068235158248431+7631697331525521036810387456*jOf a s r ∧
    6867465800156068235158248431+7631697331525521036810387456*jOf a s r < 2^k3 ∧
    drops (6867465800156068235158248431+7631697331525521036810387456*jOf a s r) k3
      (6867465800156068235158248431+7631697331525521036810387456*jOf a s r) = true)

instance (a s r k1 k2 k3 : ℕ) : Decidable (Good a s r k1 k2 k3) := by unfold Good; infer_instance

def table : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1269,2187,46,122,122,122),
  (1998,2187,369,125,125,125),
  (540,2187,1863,127,127,128),
  (54,2187,217,124,124,125),
  (783,2187,86,123,123,123),
  (1512,2187,407,125,125,126),
  (1755,2187,241,124,124,125),
  (297,2187,839,126,126,127),
  (1026,2187,316,125,125,125),
  (459,2187,66,122,122,123),
  (1188,2187,14,120,120,121),
  (1917,2187,192,124,124,124),
  (2160,2187,115,123,123,124),
  (702,2187,1053,126,126,127),
  (1431,2187,438,125,125,126),
  (9815,19683,80,126,126,126),
  (17753,19683,1471,130,130,131),
  (4631,19683,21,124,124,124),
  (11192,19683,1114,130,130,130),
  (7547,19683,362,128,128,129),
  (14108,19683,798,129,129,130),
  (986,19683,529,129,129,129),
  (2645,19683,155,127,127,127),
  (9206,19683,237,127,127,128),
  (15767,19683,1013,129,130,130),
  (11393,19683,436,128,128,129),
  (17954,19683,2727,131,131,131),
  (4832,19683,843,129,129,130),
  (458,19683,113,126,126,127),
  (7019,19683,89,126,126,127),
  (13580,19683,673,129,129,129),
  (9935,19683,77,126,126,126),
  (16496,19683,370,128,128,129),
  (3374,19683,337,128,128,128),
  (12122,19683,879,129,129,130),
  (18683,19683,306,128,128,128),
  (5561,19683,442,128,128,129),
  (1187,19683,642,129,129,129),
  (7748,19683,319,128,128,128),
  (14309,19683,256,127,128,128),
  (10664,19683,1082,130,130,130),
  (17225,19683,248,127,128,128),
  (19412,19683,529,129,129,129),
  (6290,19683,383,128,128,129),
  (12851,19683,97,126,126,127),
  (15442,19683,127,126,127,127),
  (16171,19683,938,129,129,130),
  (18277,19683,91,126,126,127),
  (1267,19683,449,128,128,129),
  (16376,19683,1307,130,130,130),
  (12002,19683,393,128,128,129),
  (13217,19683,1112,130,130,130),
  (15404,19683,247,127,128,128),
  (4874,19683,351,128,128,129),
  (3416,19683,10,123,123,123),
  (3293,19683,1508,130,130,131),
  (9854,19683,136,127,127,127),
  (11798,19683,160,127,127,127),
  (18359,19683,461,128,128,129),
  (14714,19683,692,129,129,130),
  (8153,19683,1658,130,130,131),
  (12527,19683,877,129,129,130),
  (944,19683,67,126,126,126),
  (16253,19683,467,128,128,129),
  (3131,19683,505,128,129,129),
  (18440,19683,234,127,127,128),
  (5318,19683,1392,130,130,131),
  (11879,19683,30,124,124,125),
  (13984,19683,581,129,129,129),
  (862,19683,25,124,124,125),
  (7423,19683,1821,130,130,131),
  (8395,19683,652,129,129,129),
  (1834,19683,351,128,128,129),
  (9853,19683,51,125,125,126),
  (19006,19683,825,129,129,130),
  (12445,19683,78,126,126,126),
  (4183,19683,309,128,128,128),
  (6370,19683,207,127,127,128),
  (45250,59049,1011,131,131,132)]

theorem table_phases : table.map (fun w => (w.1,w.2.1)) = OneFamilyVisitorThirdRowPayments.phases := by
  decide +kernel

theorem table_good :
    table.all (fun w => decide (Good w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2)) = true := by
  decide +kernel

/-- Membership in S1 from the guards at a row-three visitor index `j` (`m = 53135 + 59049 j`). -/
theorem old_of (j : ℕ)
    (cov : ¬ SparseOwnerReturns.Covered (53135+59049*j))
    (alive : live (SparseOwnerReturns.source (53135+59049*j)))
    (keep : Keep (SparseOwnerReturns.source (53135+59049*j)))
    (vdead : ¬ live (6867465800156068235158248431+7631697331525521036810387456*j))
    (dbl : j % 2187 ≠ 1208)
    (rows : ∀ p ∈ OneFamilyVisitorRowSourceBypass.phases, j % p.2 ≠ p.1 % p.2)
    (win : (53135+59049*j) % 247669456896 ≠ 195830983421) :
    OneFamilyRow166SourceBypass.SStarAvoidRow166
      (203230772397701402472874+229766158998662761414656*(53135+59049*j)) := by
  have src : source retainedRequest (459415627707477489+519400496868360192*(53135+59049*j)) =
      SparseOwnerReturns.source (53135+59049*j) := by
    dsimp [source,retainedRequest,SparseOwnerReturns.source]; ring
  have par : parent retainedRequest (459415627707477489+519400496868360192*(53135+59049*j)) =
      203230772397701402472874+229766158998662761414656*(53135+59049*j) := by
    dsimp [parent,retainedRequest]; ring
  refine ⟨retainedRequest,request_member,459415627707477489+519400496868360192*(53135+59049*j),
    by decide,par,by omega,src ▸ alive,src ▸ keep,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨i,hit,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=53135+59049*j := by omega
    subst same
    rcases hit with h|h|h|h|h
    · exact cov h
    all_goals omega
  · rintro ⟨i,oldLive,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=j := by omega
    subst same
    exact vdead oldLive
  · rintro ⟨r,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨a,s,k,mem,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have hj : j = a+s*k := by
      generalize s*k = z at eq ⊢
      omega
    exact rows (a,s) mem (by rw [hj, Nat.add_mul_mod_self_left])
  · rintro ⟨r,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    apply win
    have : 53135+59049*j = 195830983421+247669456896*r := by omega
    rw [this]
    omega

/-- No parent of a third-row owner source is in S2. -/
theorem not_third {a s : ℕ} (phase : (a,s) ∈ OneFamilyVisitorThirdRowPayments.phases) (r : ℕ) :
    ¬ OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow
      (203230772397701402472874+229766158998662761414656*(331967564+387420489*(a+s*r))) := by
  let m := 331967564+387420489*(a+s*r)
  rintro ⟨q,mem,t,_,contact,_,alive,_,offset,_,_,_,_,_,third⟩
  have hit : parent q t=A+S*m := contact
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drops := predecessor_contact0 t m hit
    unfold OneFamilyRetainedSource.live at alive
    rw [drops] at alive
    contradiction
  · subst q
    exact third ⟨a,s,r,phase,predecessor_contact254 t m hit⟩
  · subst q
    exact offset ⟨214+243*m,predecessor_contact11400 t m hit⟩
  · exact miss_sound A S q h t m hit

theorem good_strict {a s r k1 k2 k3 : ℕ} (phase : (a,s) ∈ OneFamilyVisitorThirdRowPayments.phases)
    (g : Good a s r k1 k2 k3) :
    let c := 203230772397701402472874+229766158998662761414656*(331967564+387420489*(a+s*r))
    OneFamilyRow166SourceBypass.SStarAvoidRow166 c ∧
      ¬ OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow c := by
  intro c
  obtain ⟨_,_,hcov,hwin,hdbl,hrows,⟨p1,lo1,hi1,d1⟩,⟨p2,lo2,hi2,d2⟩,⟨p3,lo3,hi3,d3⟩⟩ := g
  refine ⟨?_,not_third phase r⟩
  have e : 331967564+387420489*(a+s*r) = 53135+59049*jOf a s r := by unfold jOf; ring
  show OneFamilyRow166SourceBypass.SStarAvoidRow166
    (203230772397701402472874+229766158998662761414656*(331967564+387420489*(a+s*r)))
  rw [e]
  have cov : ¬ SparseOwnerReturns.Covered (53135+59049*jOf a s r) := by
    rintro ⟨p,hp,i,hi⟩
    apply hcov p hp
    rw [hi, Nat.add_mul_mod_self_left]
  have alive : live (SparseOwnerReturns.source (53135+59049*jOf a s r)) := by
    unfold live; rw [size_eq lo1 hi1 p1]; exact d1
  have rowLive : live (OneFamilyOwnerKeepSource.row166Start (53135+59049*jOf a s r)) := by
    unfold live; rw [size_eq lo2 hi2 p2]; exact d2
  have vdead : ¬ live (6867465800156068235158248431+7631697331525521036810387456*jOf a s r) := by
    unfold live; rw [size_eq lo3 hi3 p3, d3]; decide
  exact old_of (jOf a s r) cov alive ((OneFamilyOwnerKeepTwoStarts.keep_iff_row166 _).mpr rowLive)
    vdead hdbl hrows hwin

/-- Every third-row phase has a parent in S1 that is not in S2, with `10 ≤ r ≤ 2727`. -/
theorem strict_phase {a s : ℕ} (phase : (a,s) ∈ OneFamilyVisitorThirdRowPayments.phases) :
    ∃ r : ℕ, 10 ≤ r ∧ r ≤ 2727 ∧
      let c := 203230772397701402472874+229766158998662761414656*(331967564+387420489*(a+s*r))
      OneFamilyRow166SourceBypass.SStarAvoidRow166 c ∧
        ¬ OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow c := by
  have phase' := phase
  rw [← table_phases] at phase'
  obtain ⟨⟨a',s',r,k1,k2,k3⟩,mem,pair⟩ := List.mem_map.mp phase'
  simp only [Prod.mk.injEq] at pair
  obtain ⟨rfl,rfl⟩ := pair
  have g : Good a' s' r k1 k2 k3 := of_decide_eq_true (List.all_eq_true.mp table_good _ mem)
  exact ⟨r,g.1,g.2.1,good_strict phase g⟩

/-- S2 is contained in S1 and differs from it at a parent of every third-row phase. -/
theorem strict :
    (∀ c, OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow c →
      OneFamilyRow166SourceBypass.SStarAvoidRow166 c) ∧
    ∀ p ∈ OneFamilyVisitorThirdRowPayments.phases, ∃ r : ℕ, 10 ≤ r ∧ r ≤ 2727 ∧
      let c := 203230772397701402472874+229766158998662761414656*(331967564+387420489*(p.1+p.2*r))
      OneFamilyRow166SourceBypass.SStarAvoidRow166 c ∧
        ¬ OneFamilyThirdRowSourceBypass.SStarAvoidThirdRow c :=
  ⟨OneFamilyThirdRowSourceBypass.subsupport_third, fun _ hp => strict_phase hp⟩

#print axioms table_good
#print axioms strict_phase
#print axioms strict
end CollatzConjecture.OneFamilyThirdRowStrict
